import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

namespace RankThree
abbrev K := Fin 25
abbrev C := Fin 3

def gEdges : List (K × K) :=
  [(0,8),(0,15),(1,8),(1,11),(1,15),(1,16),(2,11),(2,13),(2,16),
   (2,17),(3,13),(3,14),(3,17),(3,18),(4,14),(4,18),(5,15),(5,16),(5,19),
   (6,16),(6,17),(6,19),(6,20),(7,17),(7,18),(7,20),(7,21),(8,18),
   (8,21),(9,19),(9,20),(9,22),(10,20),(10,21),(10,22),(10,23),(11,21),
   (11,23),(12,22),(12,23),(12,24),(13,23),(13,24),(14,15),(14,19),
   (14,22),(14,24)]
def hEdges : List (K × K) := (0,4) :: gEdges

def preset : K → C := fun i =>
  (#[1,1,1,1,1,0,0,0,0,0,0,0,0,0,0,2,2,2,2,1,1,1,1,1,1] : Array C)[i.val]!

lemma preset_proper (a b : K) (h : (a,b) ∈ gEdges) : preset a ≠ preset b := by
  have ha : gEdges.all (fun e => decide (preset e.1 ≠ preset e.2)) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp ha _ h)
lemma preset_first : preset 0 = 1 := rfl
lemma preset_last : preset 4 = 1 := rfl

def extend (c : C) (v : K) : C := preset v + (c-1)
lemma extend_first (c : C) : extend c 0 = c := by fin_cases c <;> decide
lemma extend_last (c : C) : extend c 4 = c := by fin_cases c <;> decide
lemma extend_proper (c : C) (a b : K) (h : (a,b) ∈ gEdges) : extend c a ≠ extend c b := by
  have hk : ∀ d e e' : C, e+d = e'+d → e=e' := by decide
  exact fun he => preset_proper a b h (hk (c-1) _ _ he)

def labList : Array (List (Fin 10)) :=
  #[[0,2,4,6],[0,2,4,7],[0,2,5,7],[0,3,5,7],[1,3,5,7],[0,2,4,8],[0,2,5,8],
  [0,3,5,8],[1,3,5,8],[0,2,6,8],[0,3,6,8],[1,3,6,8],[0,4,6,8],[1,4,6,8],
  [2,4,6,8],[1,3,5,9],[1,3,6,9],[1,4,6,9],[2,4,6,9],[1,3,7,9],[1,4,7,9],
  [2,4,7,9],[1,5,7,9],[2,5,7,9],[3,5,7,9]]
def lab (a : K) : Finset (Fin 10) := labList[a.val]!.toFinset
lemma lab_card : ∀ a : K, (lab a).card = 4 := by decide
lemma lab_disjoint (a b : K) (h : (a,b) ∈ hEdges) : Disjoint (lab a) (lab b) := by
  have ha : hEdges.all (fun e => decide (Disjoint (lab e.1) (lab e.2))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp ha _ h)
lemma lab_g (a b : K) (h : (a,b) ∈ gEdges) : Disjoint (lab a) (lab b) :=
  lab_disjoint a b (List.mem_cons_of_mem _ h)
lemma lab_anchor : Disjoint (lab 4) (lab 0) :=
  (lab_disjoint 0 4 (List.mem_cons_self ..)).symm

#print axioms lab_disjoint
end RankThree
