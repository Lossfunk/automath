import DyadicCompactor
import Mathlib.Data.List.MinMax

namespace ExecutableDyadic

open DyadicCompactor

variable {A : Type*} [LinearOrder A]

abbrev Summary (A : Type*) := List (Item A)

def singleton (x : A) : Summary A := [(x,0)]

def rightAlternates : List A → List A
  | _ :: y :: t => y :: rightAlternates t
  | _ => []

omit [LinearOrder A] in
theorem rightAlternates_flatten (B : List (A×A)) :
    rightAlternates (flattenPairs B) = pickRight B := by
  induction B with
  | nil => rfl
  | cons p t ih => simp [flattenPairs,pickRight,rightAlternates,ih]

/-- Compute the smallest overflowing level; only levels appearing in the
summary need to be considered when K is positive. -/
def leastOverflow (K : ℕ) (v : Summary A) : Option ℕ :=
  ((v.map Prod.snd).filter (fun h => decide (2 * capacity K h ≤ (levelItems v h).length))).min?

omit [LinearOrder A] in
theorem overflowing_level_mem (K : ℕ) (hK : 0 < K) (v : Summary A) (h : ℕ)
    (ov : 2 * capacity K h ≤ (levelItems v h).length) :
    h ∈ v.map Prod.snd := by
  have hc : 0 < capacity K h := Nat.mul_pos hK (DyadicBudget.denom_pos h)
  have hv : levelItems v h ≠ [] := by
    intro he
    rw [he] at ov
    simp at ov
    omega
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil _ hv
  obtain ⟨hpv,hpl⟩ := List.mem_filter.mp hp
  exact List.mem_map.mpr ⟨p,hpv,of_decide_eq_true hpl⟩

omit [LinearOrder A] in
theorem leastOverflow_some (K : ℕ) (hK : 0 < K) (v : Summary A) (h : ℕ)
    (hh : leastOverflow K v = some h) :
    2 * capacity K h ≤ (levelItems v h).length ∧
    ∀ t, 2 * capacity K t ≤ (levelItems v t).length → h ≤ t := by
  unfold leastOverflow at hh
  have mc (a b : ℕ) : min a b = a ∨ min a b = b := by
    by_cases h : a ≤ b
    · exact .inl (min_eq_left h)
    · exact .inr (min_eq_right (le_of_not_ge h))
  obtain ⟨hm,hmin⟩ := (List.min?_eq_some_iff (fun _ => le_rfl) mc
    (fun _ _ _ => le_min_iff)).mp hh
  refine ⟨of_decide_eq_true (List.mem_filter.mp hm).2,fun t ht => hmin t ?_⟩
  exact List.mem_filter.mpr ⟨overflowing_level_mem K hK v t ht,decide_eq_true ht⟩

omit [LinearOrder A] in
theorem leastOverflow_none (K : ℕ) (hK : 0 < K) (v : Summary A)
    (hh : leastOverflow K v = none) : Normal K v := by
  intro h
  by_contra! ov
  have hm := overflowing_level_mem K hK v h ov
  have hmem : h ∈ (v.map Prod.snd).filter
      (fun t => decide (2 * capacity K t ≤ (levelItems v t).length)) :=
    List.mem_filter.mpr ⟨hm,decide_eq_true ov⟩
  rw [leastOverflow,List.min?_eq_none_iff] at hh
  rw [hh] at hmem
  simp at hmem

/-- Sort the chosen level, compact the first full block by retaining the right
key of each pair, and preserve all other keys and levels. -/
def compactAt (K h : ℕ) (v : Summary A) : Summary A :=
  let keys := ((levelItems v h).map Prod.fst).mergeSort (fun x y => decide (x ≤ y))
  let b := 2 * capacity K h
  atLevel (h+1) (rightAlternates (keys.take b)) ++
    (atLevel h (keys.drop b) ++ v.filter (fun p => !(decide (p.2 = h))))

theorem compactAt_refines (K : ℕ) (hK : 0 < K) {u : List A} {v : Summary A}
    (hist : History K u v) (h : ℕ)
    (over : 2 * capacity K h ≤ (levelItems v h).length) :
    History K u (compactAt K h v) ∧ (compactAt K h v).length < v.length := by
  let f := fun p : Item A => decide (p.2 = h)
  let ps := levelItems v h
  let other := v.filter (fun p => !(f p))
  let vals := ps.map Prod.fst
  let sorted := vals.mergeSort (fun x y => decide (x ≤ y))
  let front := sorted.take (2 * capacity K h)
  let back := sorted.drop (2 * capacity K h)
  have hvp : (ps ++ other).Perm v := List.filter_append_perm f v
  have hsort : sorted.Pairwise (· ≤ ·) := List.sorted_mergeSort' (· ≤ ·) vals
  have hsvp : sorted.Perm vals := List.mergeSort_perm vals _
  have hpLength : front.length = 2 * capacity K h := by
    unfold front
    rw [List.length_take, min_eq_left]
    simpa [vals,ps,hsvp.length_eq] using over
  obtain ⟨B, ho, he, hb⟩ := pairs_of_sorted front hsort.take hpLength
  have hup : atLevel h vals = ps := by
    change List.map (fun x => (x,h)) (ps.map Prod.fst) = ps
    rw [List.map_map]
    conv_rhs => rw [← List.map_id ps]
    apply List.map_congr_left
    intro p hp
    have hh : p.2 = h := by simpa [ps,levelItems] using (List.mem_filter.mp hp).2
    exact Prod.ext rfl hh.symm
  have hsuffix : atLevel h (flattenPairs B) ++ (atLevel h back ++ other) =
      atLevel h sorted ++ other := by
    rw [he, ← List.append_assoc]
    unfold atLevel
    rw [← List.map_append]
    exact congrArg (fun l => atLevel h l ++ other) (List.take_append_drop _ _)
  have hh : (atLevel h (flattenPairs B) ++ (atLevel h back ++ other)).Perm v := by
    rw [hsuffix]
    have hg : (atLevel h sorted ++ other).Perm (atLevel h vals ++ other) :=
      (hsvp.map (fun x => (x,h))).append_right other
    rw [hup] at hg
    exact hg.trans hvp
  let tail := atLevel h back ++ other
  have prep : History K u ([] ++ atLevel h (flattenPairs B) ++ tail) :=
    .perm hist hh.symm
  change History K u (atLevel (h+1) (rightAlternates front) ++ tail) ∧
    (atLevel (h+1) (rightAlternates front) ++ tail).length < v.length
  rw [← he,rightAlternates_flatten]
  refine ⟨.compact prep ho hb, ?_⟩
  have hlenEq := hh.length_eq
  simp [tail,atLevel,flatten_length,pickRight] at hlenEq ⊢
  have bb : 0 < B.length := by rw [hb]; exact Nat.mul_pos hK (DyadicBudget.denom_pos h)
  omega

/-- Structurally recursive normalization, with a state-size fuel budget. -/
def normalizeFuel (K : ℕ) : ℕ → Summary A → Summary A
  | 0, v => v
  | n+1, v =>
      match leastOverflow K v with
      | none => v
      | some h => normalizeFuel K n (compactAt K h v)

def normalize (K : ℕ) (v : Summary A) : Summary A := normalizeFuel K v.length v

theorem normalizeFuel_refines (K : ℕ) (hK : 0 < K) (fuel : ℕ)
    {u : List A} {v : Summary A} (hist : History K u v) (hf : v.length ≤ fuel) :
    History K u (normalizeFuel K fuel v) ∧ Normal K (normalizeFuel K fuel v) := by
  induction fuel generalizing v with
  | zero =>
    have hv : v = [] := List.length_eq_zero_iff.mp (by omega)
    subst v
    refine ⟨hist,fun h => ?_⟩
    have hpos : 0 < capacity K h := Nat.mul_pos hK (DyadicBudget.denom_pos h)
    simpa [normalizeFuel,levelItems] using (show 0 < 2 * capacity K h by omega)
  | succ n ih =>
    cases he : leastOverflow K v with
    | none =>
      simpa only [normalizeFuel,he] using And.intro hist (leastOverflow_none K hK v he)
    | some h =>
      obtain ⟨hn,hs⟩ := compactAt_refines K hK hist h (leastOverflow_some K hK v h he).1
      simpa only [normalizeFuel,he] using ih hn (by omega)

theorem normalize_refines (K : ℕ) (hK : 0 < K) {u : List A} {v : Summary A}
    (hist : History K u v) : History K u (normalize K v) ∧ Normal K (normalize K v) :=
  normalizeFuel_refines K hK _ hist le_rfl

def merge (K : ℕ) (a b : Summary A) : Summary A := normalize K (a ++ b)

def update (K : ℕ) (s : Summary A) (x : A) : Summary A := merge K s (singleton x)

theorem singleton_refines (K : ℕ) (hK : 0 < K) (x : A) :
    History K [x] (singleton x) ∧ Normal K (singleton x) := by
  refine ⟨.leaf x,fun h => ?_⟩
  have hp : 0 < capacity K h := Nat.mul_pos hK (DyadicBudget.denom_pos h)
  have hl : (levelItems (singleton x) h).length ≤ 1 := by
    unfold levelItems
    exact List.filter_sublist.length_le
  omega

theorem merge_refines (K : ℕ) (hK : 0 < K)
    {u v : List A} {a b : Summary A} (ha : History K u a) (hb : History K v b) :
    History K (u++v) (merge K a b) ∧ Normal K (merge K a b) :=
  normalize_refines K hK (.join ha hb)

theorem update_refines (K : ℕ) (hK : 0 < K)
    {u : List A} {s : Summary A} (hu : History K u s) (x : A) :
    History K (u++[x]) (update K s x) ∧ Normal K (update K s x) :=
  merge_refines K hK hu (.leaf x)

inductive Program (A : Type*) where
  | empty : Program A
  | leaf : A → Program A
  | append : Program A → Program A → Program A
  | push : Program A → A → Program A

def Program.input : Program A → List A
  | .empty => []
  | .leaf x => [x]
  | .append a b => a.input ++ b.input
  | .push a x => a.input ++ [x]

def Program.run (K : ℕ) : Program A → Summary A
  | .empty => []
  | .leaf x => singleton x
  | .append a b => merge K (a.run K) (b.run K)
  | .push a x => update K (a.run K) x

theorem program_refines (K : ℕ) (hK : 0 < K) (e : Program A) :
    History K e.input (e.run K) ∧ Normal K (e.run K) := by
  induction e with
  | empty =>
    refine ⟨.empty,fun h => ?_⟩
    have hp : 0 < capacity K h := Nat.mul_pos hK (DyadicBudget.denom_pos h)
    simpa [Program.run,levelItems] using (show 0 < 2 * capacity K h by omega)
  | leaf x => exact singleton_refines K hK x
  | append a b ia ib => exact merge_refines K hK ia.1 ib.1
  | push a x ia => exact update_refines K hK ia.1 x

/-- All query arithmetic on natural weights and ranks is executable. -/
def rankNat (q : A) : Summary A → ℕ
  | [] => 0
  | (x,h)::t => (if x ≤ q then 2^h else 0) + rankNat q t

theorem rankNat_eq (q : A) (v : Summary A) : (rankNat q v : ℝ) = estimate q v := by
  induction v with
  | nil => simp [rankNat,estimate,total]
  | cons p t ih =>
    obtain ⟨x,h⟩ := p
    change ((if x ≤ q then (2:ℕ)^h else 0) + rankNat q t : ℕ) =
      ((if x ≤ q then weight h else 0) + estimate q t : ℝ)
    by_cases hp : x ≤ q <;> simp [hp,weight,ih,Nat.cast_add]

/-- Concrete minimum-CDF-crossing inverse query; zero is deliberately rejected. -/
def inverseNat (r : ℕ) (v : Summary A) : Option A :=
  if r = 0 then none
  else ((v.map Prod.fst).filter (fun x => decide (r ≤ rankNat x v))).min?

theorem inverseNat_spec (K : ℕ) (hK : 0 < K) {u : List A} {v : Summary A}
    (h : History K u v) (r : ℕ) (hr : 0 < r) (hn : r ≤ u.length) :
    ∃ x ∈ u, inverseNat r v = some x ∧
      (r : ℝ) ≤ (plainRank x u : ℝ) ∧
      (rankBy (· < x) u : ℝ) < (r : ℝ) + (u.length : ℝ)/(2*K) := by
  obtain ⟨x,hm,hinput,hrEst,hmin,hlo,hhi⟩ :=
    anytime_inverse_quantile K hK h (r : ℝ) (by exact_mod_cast hr) (by exact_mod_cast hn)
  refine ⟨x,hinput,?_,hlo,hhi⟩
  have mc (a b : A) : min a b = a ∨ min a b = b := by
    by_cases hh : a ≤ b
    · exact .inl (min_eq_left hh)
    · exact .inr (min_eq_right (le_of_not_ge hh))
  have hxRank : r ≤ rankNat x v := by
    rw [← rankNat_eq] at hrEst
    exact_mod_cast hrEst
  simp only [inverseNat,Nat.ne_of_gt hr,if_false]
  apply (List.min?_eq_some_iff (fun _ => le_rfl) mc
      (fun _ _ _ => le_min_iff) (fun _ _ _ _ => le_antisymm)).mpr
  refine ⟨List.mem_filter.mpr ⟨hm,decide_eq_true hxRank⟩,?_⟩
  intro y hy
  obtain ⟨hy,hry⟩ := List.mem_filter.mp hy
  apply hmin y hy
  rw [← rankNat_eq]
  exact_mod_cast (show r ≤ rankNat y v from of_decide_eq_true hry)

/-- End-to-end certificate for concrete arbitrary update-and-merge trees. -/
theorem program_rank_and_space (K : ℕ) (hK : 0 < K) (e : Program A) (q : A) :
    (0 ≤ (plainRank q e.input : ℝ) - rankNat q (e.run K) ∧
      (plainRank q e.input : ℝ) - rankNat q (e.run K) ≤ (e.input.length : ℝ)/(2*K)) ∧
      (let H := e.input.length.log2 + 1
       let J := (H+1).log2
       (e.run K).length ≤ H * (2 * (K * ((H+1) * (J+1) * (J+2))))) := by
  obtain ⟨hr, hn⟩ := program_refines K hK e
  refine ⟨?_,anytime_dyadic_space K hK hr hn⟩
  rw [rankNat_eq]
  exact anytime_rank_error K hK q hr

theorem program_inverse_quantile (K : ℕ) (hK : 0 < K) (e : Program A)
    (r : ℕ) (hr : 0 < r) (hn : r ≤ e.input.length) :
    ∃ x ∈ e.input, inverseNat r (e.run K) = some x ∧
      (r : ℝ) ≤ (plainRank x e.input : ℝ) ∧
      (rankBy (· < x) e.input : ℝ) < (r : ℝ) + (e.input.length : ℝ)/(2*K) :=
  inverseNat_spec K hK (program_refines K hK e).1 r hr hn

#print axioms program_inverse_quantile
#print axioms program_rank_and_space
#print axioms inverseNat_spec
#print axioms leastOverflow_some
#print axioms compactAt_refines
#print axioms normalize_refines
#print axioms merge_refines
#print axioms update_refines

/- An execution test, not part of the correctness proof. -/
#eval
  let a : Program ℕ := .push (.leaf 0) 1
  let b : Program ℕ := .push (.leaf 2) 3
  let s := (.append a b : Program ℕ).run 1
  (s, rankNat 2 s, inverseNat 3 s)

end ExecutableDyadic
