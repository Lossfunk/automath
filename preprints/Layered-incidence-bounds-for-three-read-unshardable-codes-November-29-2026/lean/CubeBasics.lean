import Examples
import Mathlib.Tactic.FinCases

namespace Unshardable
namespace Cube31

def support (i : Fin 30) : Finset (Fin 31) := ![{3, 15, 16}, {3, 23, 24}, {4, 17, 18}, {4, 25, 26}, {5, 19, 20}, {5, 27, 28}, {6, 21, 22}, {6, 29, 30}, {0, 3, 4}, {0, 5, 6}, {7, 15, 17}, {7, 23, 25}, {8, 16, 18}, {8, 24, 26}, {9, 19, 21}, {9, 27, 29}, {10, 20, 22}, {10, 28, 30}, {1, 7, 8}, {1, 9, 10}, {11, 15, 19}, {11, 23, 27}, {12, 16, 20}, {12, 24, 28}, {13, 17, 21}, {13, 25, 29}, {14, 18, 22}, {14, 26, 30}, {2, 11, 12}, {2, 13, 14}] i
def pivot (i : Fin 30) : Fin 31 := ![16, 23, 17, 4, 5, 28, 6, 30, 3, 0, 7, 25, 18, 8, 19, 29, 20, 10, 1, 9, 15, 27, 12, 24, 21, 13, 14, 26, 11, 2] i
def inc (v : Fin 31) : Finset (Fin 30) := ![{8, 9}, {18, 19}, {28, 29}, {0, 1, 8}, {2, 3, 8}, {4, 5, 9}, {6, 7, 9}, {10, 11, 18}, {12, 13, 18}, {14, 15, 19}, {16, 17, 19}, {20, 21, 28}, {22, 23, 28}, {24, 25, 29}, {26, 27, 29}, {0, 10, 20}, {0, 12, 22}, {2, 10, 24}, {2, 12, 26}, {4, 14, 20}, {4, 16, 22}, {6, 14, 24}, {6, 16, 26}, {1, 11, 21}, {1, 13, 23}, {3, 11, 25}, {3, 13, 27}, {5, 15, 21}, {5, 17, 23}, {7, 15, 25}, {7, 17, 27}] v

theorem inc_eq (v : Fin 31) : incidence support v = inc v := by
  fin_cases v <;> decide

theorem support_size : ∀ i, (support i).card ≤ 3 := by decide

theorem pivot_mem : ∀ i, pivot i ∈ support i := by decide

theorem pivot_inj : Function.Injective pivot := by
  let P := ∀ a b : Fin 30, pivot a = pivot b → a = b
  change P
  decide

theorem one (a : Fin 31) : 2 ≤ (inc a).card := by fin_cases a <;> decide
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem two (a : Fin 31) :
    ∀ b : Fin 31, a < b → 4 ≤ (inc a ∪ inc b).card := by
  fin_cases a <;> decide

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
theorem three (a : Fin 31) :
    ∀ b c : Fin 31, a < b → b < c →
      6 ≤ (inc a ∪ inc b ∪ inc c).card := by
  fin_cases a <;> decide

end Cube31
end Unshardable
