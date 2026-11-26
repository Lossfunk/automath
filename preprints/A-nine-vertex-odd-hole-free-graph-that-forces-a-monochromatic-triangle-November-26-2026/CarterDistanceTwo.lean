import Mathlib.Data.Fintype.Pi

namespace CarterDistanceTwo
set_option maxRecDepth 10000

def adjacent (a b : Fin 10) : Bool :=
  let p := min a.val b.val
  let q := max a.val b.val
  a != b && !((q < 7 && ((p + 1) % 7 == q || (q + 1) % 7 == p)) ||
    (p == 7 && q == 8) || (p == 0 && q == 7) || (p == 2 && q == 8))

def redPairs : List (Nat × Nat) :=
  [(0, 2), (0, 3), (0, 8), (1, 3), (1, 4), (1, 7), (1, 8), (2, 4), (2, 7), (3, 9),
    (4, 9), (5, 7), (5, 8), (5, 9), (6, 7), (6, 8), (6, 9)]

def color (a b : Fin 10) : Bool := redPairs.contains (min a.val b.val, max a.val b.val)

theorem symmetric : ∀ a b : Fin 10, color a b = color b a := by decide

theorem no_mono_triangle : ∀ a b c : Fin 10,
    ¬ (adjacent a b = true ∧ adjacent a c = true ∧ adjacent b c = true ∧
      color a b = color a c ∧ color a b = color b c) := by decide

def cycleMap (i : Fin 5) : Fin 10 := ([7, 1, 8, 0, 2] : List (Fin 10)).getD i.val 0

theorem cycle_injective : Function.Injective cycleMap := by
  show ∀ a b : Fin 5, cycleMap a = cycleMap b → a = b
  decide

theorem cycle_induced : ∀ i j : Fin 5, adjacent (cycleMap i) (cycleMap j) = true ↔
    (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val := by decide

theorem distance_two_boundary :
    (∃ f : Fin 5 → Fin 10, Function.Injective f ∧
      (∀ i j, adjacent (f i) (f j) = true ↔
        (i.val + 1) % 5 = j.val ∨ (j.val + 1) % 5 = i.val)) ∧
    (∃ c : Fin 10 → Fin 10 → Bool, (∀ a b, c a b = c b a) ∧
      ∀ a b d, ¬ (adjacent a b = true ∧ adjacent a d = true ∧ adjacent b d = true ∧
        c a b = c a d ∧ c a b = c b d)) :=
  ⟨⟨cycleMap,cycle_injective,cycle_induced⟩, ⟨color,symmetric,no_mono_triangle⟩⟩

#print axioms distance_two_boundary
end CarterDistanceTwo
