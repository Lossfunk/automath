import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace CarterRamsey

/-- Boolean adjacency of `K₂ ∨ C₇ᶜ`: 0 through 6 are the antihole
vertices, and 7 and 8 are the universal vertices. -/
def adjacent (a b : Fin 9) : Bool :=
  a != b && !(a.val < 7 && b.val < 7 &&
    ((a.val + 1) % 7 == b.val || (b.val + 1) % 7 == a.val))

def Adj (a b : Fin 9) : Prop := adjacent a b = true
instance (a b : Fin 9) : Decidable (Adj a b) := inferInstanceAs (Decidable (_ = true))

theorem adj_symm : ∀ a b : Fin 9, Adj a b ↔ Adj b a := by decide
theorem adj_irrefl : ∀ a : Fin 9, ¬ Adj a a := by decide

def Triangle (a b c : Fin 9) : Prop := Adj a b ∧ Adj a c ∧ Adj b c
instance (a b c : Fin 9) : Decidable (Triangle a b c) :=
  inferInstanceAs (Decidable (Adj a b ∧ Adj a c ∧ Adj b c))

def Clique (s : Finset (Fin 9)) : Prop :=
  ∀ a b : Fin 9, a ∈ s → b ∈ s → a ≠ b → Adj a b
instance (s : Finset (Fin 9)) : Decidable (Clique s) :=
  inferInstanceAs (Decidable (∀ a b : Fin 9, a ∈ s → b ∈ s → a ≠ b → Adj a b))

theorem no_clique_six : ∀ s : Finset (Fin 9), s.card = 6 → ¬ Clique s := by decide

/-- The adjacency is induced: every nonconsecutive pair is a nonedge. -/
def CycleAdj {n : ℕ} (i j : Fin n) : Prop :=
  (i.val + 1) % n = j.val ∨ (j.val + 1) % n = i.val

instance {n : ℕ} (i j : Fin n) : Decidable (CycleAdj i j) :=
  inferInstanceAs (Decidable (_ = _ ∨ _ = _))

def HasInducedCycle (n : ℕ) : Prop :=
  ∃ f : Fin n → Fin 9, Function.Injective f ∧
    ∀ i j, Adj (f i) (f j) ↔ CycleAdj i j

private theorem no_five_configuration :
    ∀ a b c d e : Fin 9,
      ¬ (Adj a b ∧ Adj b c ∧ ¬ Adj a c ∧ Adj c d ∧ ¬ Adj a d ∧ ¬ Adj b d ∧
      Adj d e ∧ Adj a e ∧ ¬ Adj b e ∧ ¬ Adj c e) := by decide

theorem no_five_hole : ¬ HasInducedCycle 5 := by
  rintro ⟨f, _, h⟩
  exact no_five_configuration (f 0) (f 1) (f 2) (f 3) (f 4)
    ⟨(h 0 1).2 (by decide), (h 1 2).2 (by decide), (fun p => (by decide : ¬ CycleAdj (0 : Fin 5) 2) ((h 0 2).1 p)),
    (h 2 3).2 (by decide), (fun p => (by decide : ¬ CycleAdj (0 : Fin 5) 3) ((h 0 3).1 p)),
    (fun p => (by decide : ¬ CycleAdj (1 : Fin 5) 3) ((h 1 3).1 p)),
    (h 3 4).2 (by decide), (h 0 4).2 (by decide),
    (fun p => (by decide : ¬ CycleAdj (1 : Fin 5) 4) ((h 1 4).1 p)),
    (fun p => (by decide : ¬ CycleAdj (2 : Fin 5) 4) ((h 2 4).1 p))⟩

private theorem no_independent_triple :
    ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c →
      ¬ Adj a b → ¬ Adj a c → ¬ Adj b c → False := by decide

theorem no_long_hole (n : ℕ) (hn : 6 ≤ n) : ¬ HasInducedCycle n := by
  rintro ⟨f, hi, h⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨2, by omega⟩
  let c : Fin n := ⟨4, by omega⟩
  have hab : a ≠ b := by intro e; have he := congrArg Fin.val e; simp [a,b,c] at he
  have hac : a ≠ c := by intro e; have he := congrArg Fin.val e; simp [a,b,c] at he
  have hbc : b ≠ c := by intro e; have he := congrArg Fin.val e; simp [a,b,c] at he
  apply no_independent_triple (f a) (f b) (f c) (hi.ne hab) (hi.ne hac) (hi.ne hbc)
  · intro had
    have hh := (h a b).1 had
    simp [CycleAdj, a, b, Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 3 < n by omega)] at hh
  · intro had
    have hh := (h a c).1 had
    simp [CycleAdj, a, c, Nat.mod_eq_of_lt (show 1 < n by omega),
      Nat.mod_eq_of_lt (show 5 < n by omega)] at hh
  · intro had
    have hh := (h b c).1 had
    simp [CycleAdj, b, c, Nat.mod_eq_of_lt (show 3 < n by omega),
      Nat.mod_eq_of_lt (show 5 < n by omega)] at hh

theorem no_odd_hole (n : ℕ) (hn : 5 ≤ n) (_ : n % 2 = 1) : ¬ HasInducedCycle n := by
  by_cases he : n = 5
  · subst n
    exact no_five_hole
  · exact no_long_hole n (by omega)

private theorem inner_vertex_arrow :
    ∀ d : Fin 8 → Bool, ∃ u v w : Fin 8,
      Triangle u.castSucc v.castSucc w.castSucc ∧ d u = d v ∧ d u = d w := by decide

private theorem apex_adjacent : ∀ v : Fin 8, Adj 8 v.castSucc := by decide

def MonochromaticTriangle (color : Fin 9 → Fin 9 → Bool) (a b c : Fin 9) : Prop :=
  Triangle a b c ∧ color a b = color a c ∧ color a b = color b c

/-- Colors are extended arbitrarily to nonedges. Symmetry on edges, as for
an honest coloring of unordered edges, is enough. -/
theorem edge_arrow (color : Fin 9 → Fin 9 → Bool)
    (_ : ∀ a b, Adj a b → color a b = color b a) :
    ∃ a b c, MonochromaticTriangle color a b c := by
  let d : Fin 8 → Bool := fun v => color 8 v.castSucc
  obtain ⟨u, v, w, ht, huv, huw⟩ := inner_vertex_arrow d
  let a := u.castSucc
  let b := v.castSucc
  let c := w.castSucc
  change color 8 a = color 8 b at huv
  change color 8 a = color 8 c at huw
  change Triangle a b c at ht
  by_cases hab : color a b = color 8 a
  · exact ⟨8, a, b, ⟨apex_adjacent u, apex_adjacent v, ht.1⟩, huv, hab.symm⟩
  by_cases hac : color a c = color 8 a
  · exact ⟨8, a, c, ⟨apex_adjacent u, apex_adjacent w, ht.2.1⟩, huw, hac.symm⟩
  by_cases hbc : color b c = color 8 a
  · exact ⟨8, b, c, ⟨apex_adjacent v, apex_adjacent w, ht.2.2⟩, huv.symm.trans huw, huv.symm.trans hbc.symm⟩
  refine ⟨a,b,c,ht,?_,?_⟩
  · cases h : color 8 a <;> simp [h] at hab hac <;> rw [hab, hac]
  · cases h : color 8 a <;> simp [h] at hab hbc <;> rw [hab, hbc]

/-- Explicit positive answer to the K₆-free part of Daniel Carter's
Problem 33 (Barbados Graph Theory Workshop 2026). -/
theorem carter_K6_witness :
    (∀ a : Fin 9, ¬ Adj a a) ∧ (∀ a b, Adj a b ↔ Adj b a) ∧
    (∀ s : Finset (Fin 9), s.card = 6 → ¬ Clique s) ∧
    (∀ n : ℕ, 5 ≤ n → n % 2 = 1 → ¬ HasInducedCycle n) ∧
    (∀ color : Fin 9 → Fin 9 → Bool, (∀ a b, Adj a b → color a b = color b a) →
      ∃ a b c, MonochromaticTriangle color a b c) :=
  ⟨adj_irrefl, adj_symm, no_clique_six, no_odd_hole, edge_arrow⟩

#print axioms carter_K6_witness
end CarterRamsey
