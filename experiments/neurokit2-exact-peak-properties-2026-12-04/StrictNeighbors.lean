import Mathlib.Data.Int.Order.Basic
import Mathlib.Data.List.Sort

namespace StrictNeighbors

-- Each recursive call consumes a query or a valley. Missing means none.
def merge (qs vs : List Int) (prev : Option Int := none) : List (Option Int) :=
  match qs, vs with
  | [], _ => []
  | _ :: qs, [] => prev :: merge qs [] prev
  | q :: qs, v :: vs =>
    if v < q then merge (q :: qs) vs (some v)
    else prev :: merge qs (v :: vs) prev
termination_by qs.length + vs.length

def scan (vs : List Int) (prev : Option Int) (q : Int) :=
  ((vs.filter (fun v => decide (v < q))).getLast?).or prev

private theorem last_cons_or (xs : List Int) (v : Int) (p : Option Int) :
    ((v :: xs).getLast?).or p = xs.getLast?.or (some v) := by
  cases xs <;> simp [List.getLast?_cons]

theorem merge_eq_scan (qs vs : List Int) (p : Option Int)
    (hq : qs.Pairwise (· ≤ ·)) (hv : vs.Pairwise (· ≤ ·)) :
    merge qs vs p = qs.map (scan vs p) := by
  cases qs with
  | nil => simp [merge]
  | cons q qs =>
    have qh := List.pairwise_cons.mp hq
    cases vs with
    | nil =>
      simp only [merge, List.map_cons, scan, List.filter_nil, List.getLast?_nil]
      exact congrArg (List.cons p) (merge_eq_scan qs [] p qh.2 hv)
    | cons v vs =>
      have vh := List.pairwise_cons.mp hv
      by_cases h : v < q
      · rw [merge, if_pos h, merge_eq_scan (q :: qs) vs (some v) hq vh.2]
        apply List.map_congr_left
        intro q' hmem
        have h' : v < q' := by
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact h
          · exact lt_of_lt_of_le h (qh.1 q' hm)
        simp [scan, h', last_cons_or]
      · rw [merge, if_neg h, merge_eq_scan qs (v :: vs) p qh.2 hv]
        have f : (v :: vs).filter (fun x => decide (x < q)) = [] := by
          apply List.filter_eq_nil_iff.2
          intro x hx
          have h' : q ≤ x := by
            rcases List.mem_cons.mp hx with rfl | hm
            · exact le_of_not_gt h
            · exact le_trans (le_of_not_gt h) (vh.1 x hm)
          simp [not_lt_of_ge h']
        simp [List.map_cons, scan, f]
termination_by qs.length + vs.length

-- Reflection sends right-neighbor queries to left-neighbor queries.
def reflect (xs : List Int) : List Int := xs.reverse.map (fun x => -x)

theorem reflect_sorted (vs : List Int) (hv : vs.Pairwise (· ≤ ·)) :
    (reflect vs).Pairwise (· ≤ ·) := by
  rw [reflect, List.pairwise_map, List.pairwise_reverse]
  exact hv.imp (fun h => by omega)

theorem reflected_scan (vs : List Int) (q : Int) :
    (scan (reflect vs) none (-q)).map (fun x => -x) =
      (vs.filter (fun v => decide (q < v))).head? := by
  simp only [scan, reflect, List.filter_map, Function.comp_def, Int.neg_lt_neg_iff,
    List.filter_reverse, List.getLast?_map, List.getLast?_reverse, Option.or_none,
    Option.map_map, Function.comp_def, Int.neg_neg, Option.map_id']

def successors (qs vs : List Int) : List (Option Int) :=
   ((merge (reflect qs) (reflect vs)).map (Option.map (fun x => -x))).reverse

theorem successors_eq_scan (qs vs : List Int)
    (hq : qs.Pairwise (· ≤ ·)) (hv : vs.Pairwise (· ≤ ·)) :
    successors qs vs = qs.map (fun q => (vs.filter (fun v => decide (q < v))).head?) := by
  rw [successors, merge_eq_scan _ _ _ (reflect_sorted _ hq) (reflect_sorted _ hv)]
  unfold reflect
  rw [List.map_map, List.map_map]
  change ((qs.reverse.map (fun q => (scan (reflect vs) none (-q)).map (fun x => -x))).reverse) = _
  simp only [reflected_scan, ← List.map_reverse, List.reverse_reverse]

-- Counting recursive state transitions, including costs to emit when empty.
def steps (qs vs : List Int) : Nat :=
  match qs, vs with
  | [], _ => 0
  | _ :: qs, [] => 1 + steps qs []
  | q :: qs, v :: vs =>
      1 + if v < q then steps (q :: qs) vs else steps qs (v :: vs)
termination_by qs.length + vs.length

theorem steps_le (qs vs : List Int) : steps qs vs ≤ qs.length + vs.length := by
  cases qs with
  | nil => simp [steps]
  | cons q qs =>
    cases vs with
    | nil =>
      have h := steps_le qs []
      rw [steps]
      simp at h ⊢
      omega
    | cons v vs =>
      rw [steps]
      split
      · have h := steps_le (q :: qs) vs
        simp only [List.length_cons] at h ⊢
        omega
      · have h := steps_le qs (v :: vs)
        simp only [List.length_cons] at h ⊢
        omega
termination_by qs.length + vs.length

-- The forward successor cursor used by the C implementation (strict at ties).
def nextMerge (qs vs : List Int) : List (Option Int) :=
  match qs, vs with
  | [], _ => []
  | _ :: qs, [] => none :: nextMerge qs []
  | q :: qs, v :: vs =>
    if v ≤ q then nextMerge (q :: qs) vs
    else some v :: nextMerge qs (v :: vs)
termination_by qs.length + vs.length

theorem nextMerge_eq_scan (qs vs : List Int) (hq : qs.Pairwise (· ≤ ·)) :
    nextMerge qs vs = qs.map (fun q => (vs.filter (fun v => decide (q < v))).head?) := by
  cases qs with
  | nil => simp [nextMerge]
  | cons q qs =>
    have qh := List.pairwise_cons.mp hq
    cases vs with
    | nil =>
      rw [nextMerge, nextMerge_eq_scan qs [] qh.2]
      rfl
    | cons v vs =>
      by_cases h : v ≤ q
      · rw [nextMerge, if_pos h, nextMerge_eq_scan (q :: qs) vs hq]
        apply List.map_congr_left
        intro q' hmem
        have h' : v ≤ q' := by
          rcases List.mem_cons.mp hmem with rfl | hm
          · exact h
          · exact le_trans h (qh.1 q' hm)
        simp [List.filter_cons, not_lt_of_ge h']
      · rw [nextMerge, if_neg h, nextMerge_eq_scan qs (v :: vs) qh.2]
        simp [List.filter_cons, lt_of_not_ge h]
termination_by qs.length + vs.length

#print axioms nextMerge_eq_scan

#print axioms steps_le

#print axioms merge_eq_scan
#print axioms successors_eq_scan
end StrictNeighbors

