import DyadicBudget
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.List.Pairwise
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace DyadicCompactor
variable {A : Type*} [LinearOrder A]

/-- A sorted even block written as successive ordered pairs. -/
def OrderedPairs (B : List (A × A)) : Prop :=
  (∀ p ∈ B, p.1 ≤ p.2) ∧ B.Pairwise (fun p q => p.2 ≤ q.1)

def pickRight : List (A × A) → List A := List.map Prod.snd

def flattenPairs : List (A × A) → List A
  | [] => []
  | p :: t => p.1 :: p.2 :: flattenPairs t

def plainRank (q : A) : List A → ℕ
  | [] => 0
  | x :: t => (if x ≤ q then 1 else 0) + plainRank q t

omit [LinearOrder A] in
theorem flatten_length (B : List (A × A)) :
    (flattenPairs B).length = 2 * B.length := by
  induction B with
  | nil => simp [flattenPairs]
  | cons p t ih => simp [flattenPairs, ih]; omega

theorem plainRank_below_all_zero (q : A) (B : List (A × A))
    (h : ∀ p ∈ B, q < p.1 ∧ q < p.2) :
    plainRank q (flattenPairs B) = 0 ∧ plainRank q (pickRight B) = 0 := by
  induction B with
  | nil => simp [flattenPairs, pickRight, plainRank]
  | cons p t ih =>
    obtain ⟨h1,h2⟩ := h p (by simp)
    obtain ⟨ht1,ht2⟩ := ih (fun a ha => h a (by simp [ha]))
    simp [flattenPairs,pickRight,plainRank,not_le_of_gt h1,not_le_of_gt h2,ht1,
      show plainRank q (List.map Prod.snd t) = 0 from ht2]

/-- Keeping right endpoints incurs a one-sided rank error of at most one unit. -/
theorem pair_compaction_rank (q : A) (B : List (A × A)) (h : OrderedPairs B) :
    2 * plainRank q (pickRight B) ≤ plainRank q (flattenPairs B) ∧
    plainRank q (flattenPairs B) ≤ 2 * plainRank q (pickRight B) + 1 := by
  induction B with
  | nil => simp [flattenPairs,pickRight,plainRank]
  | cons p t ih =>
    have hp := h.1 p (by simp)
    have htail : OrderedPairs t := ⟨fun a ha => h.1 a (by simp [ha]), h.2.tail⟩
    have hi := ih htail
    change (2 * ((if p.2 ≤ q then 1 else 0) + plainRank q (pickRight t)) ≤
      (if p.1 ≤ q then 1 else 0) + ((if p.2 ≤ q then 1 else 0) + plainRank q (flattenPairs t))) ∧
      (if p.1 ≤ q then 1 else 0) + ((if p.2 ≤ q then 1 else 0) + plainRank q (flattenPairs t)) ≤
      2 * ((if p.2 ≤ q then 1 else 0) + plainRank q (pickRight t)) + 1
    by_cases h₂ : p.2 ≤ q
    · simp [h₂,hp.trans h₂]; omega
    · by_cases h₁ : p.1 ≤ q
      · have z := plainRank_below_all_zero q t (fun a ha => by
          have hq := (lt_of_not_ge h₂).trans_le ((List.pairwise_cons.mp h.2).1 a ha)
          exact ⟨hq,hq.trans_le (htail.1 a ha)⟩)
        simp [h₂,h₁,z.1,z.2]
      · simpa [h₂,h₁] using hi

abbrev Item (A : Type*) := A × ℕ

def atLevel (h : ℕ) (xs : List A) : List (Item A) := xs.map (fun x => (x,h))

def weight (h : ℕ) : ℝ := 2 ^ h

def total (f : A → ℕ → ℝ) (items : List (Item A)) : ℝ :=
  (items.map (fun p => f p.1 p.2)).sum

omit [LinearOrder A] in
theorem total_append (f : A → ℕ → ℝ) (u v : List (Item A)) :
    total f (u ++ v) = total f u + total f v := by simp [total]

omit [LinearOrder A] in
theorem total_level_const (f : ℕ → ℝ) (h : ℕ) (u : List A) :
    total (fun _ => f) (atLevel h u) = (u.length : ℝ) * f h := by
  induction u with
  | nil => simp [total,atLevel]
  | cons x xs ih =>
    simpa [total,atLevel,List.length_cons,Nat.cast_add,add_mul,add_comm,add_left_comm] using
      congrArg (fun t : ℝ => f h + t) ih

def estimate (q : A) : List (Item A) → ℝ := total (fun x h => if x ≤ q then weight h else 0)

def mass : List (Item A) → ℝ := total (fun _ => weight)

noncomputable def allowance (K : ℕ) (h : ℕ) : ℝ :=
  weight h * DyadicBudget.theta h / (2*K)

noncomputable def credit (K : ℕ) : List (Item A) → ℝ := total (fun _ => allowance K)

theorem estimate_atLevel (q : A) (h : ℕ) (u : List A) :
    estimate q (atLevel h u) = (plainRank q u : ℝ) * weight h := by
  induction u with
  | nil => simp [estimate,total,atLevel,plainRank]
  | cons x xs ih =>
    change (if x ≤ q then weight h else 0) + estimate q (atLevel h xs) =
      ((if x ≤ q then 1 else 0) + plainRank q xs : ℕ) * weight h
    rw [ih]
    by_cases hx : x ≤ q <;> simp [hx,Nat.cast_add,add_mul]

def capacity (K h : ℕ) := K * DyadicBudget.denom h

theorem promotion_allowance (K h : ℕ) (hK : 0 < K) :
    (capacity K h : ℝ) * allowance K (h+1) =
      (2 * capacity K h : ℕ) * allowance K h + weight h := by
  have hk : (K : ℝ) ≠ 0 := by positivity
  have hd : (DyadicBudget.denom h : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt (DyadicBudget.denom_pos h))
  simp only [capacity, allowance, weight, Nat.cast_mul, Nat.cast_ofNat, pow_succ]
  rw [DyadicBudget.theta_succ]
  field_simp
  ring

/-- Any stream/merge-tree history: start with singletons, join arbitrary
partial states, and compact any sorted even full block of one level. -/
inductive History (K : ℕ) : List A → List (Item A) → Prop
  | empty : History K [] []
  | leaf (x : A) : History K [x] [(x,0)]
  | join {u v a b} : History K u a → History K v b → History K (u++v) (a++b)
  | perm {u a b} : History K u a → a.Perm b → History K u b
  | compact {u pre post h B} :
    History K u (pre ++ atLevel h (flattenPairs B) ++ post) →
    OrderedPairs B → B.length = capacity K h →
    History K u (pre ++ atLevel (h+1) (pickRight B) ++ post)

theorem plainRank_append (q : A) (u v : List A) :
    plainRank q (u ++ v) = plainRank q u + plainRank q v := by
  induction u with
  | nil => simp [plainRank]
  | cons x xs ih => simp [plainRank,ih,add_assoc]

omit [LinearOrder A] in
theorem total_perm (f : A → ℕ → ℝ) {u v : List (Item A)} (h : u.Perm v) :
    total f u = total f v := (h.map _).sum_eq

theorem estimate_append (q : A) (u v : List (Item A)) :
    estimate q (u ++ v) = estimate q u + estimate q v := total_append _ _ _

omit [LinearOrder A] in
theorem mass_append (u v : List (Item A)) :
    mass (u ++ v) = mass u + mass v := total_append _ _ _

omit [LinearOrder A] in
theorem credit_append (K : ℕ) (u v : List (Item A)) :
    credit K (u ++ v) = credit K u + credit K v := total_append _ _ _

omit [LinearOrder A] in
theorem credit_le_mass (K : ℕ) (hK : 0 < K) (items : List (Item A)) :
    credit K items ≤ mass items / (2*K) := by
  simp only [credit,mass,total]
  induction items with
  | nil => simp
  | cons p t ih =>
    simp only [List.map_cons,List.sum_cons,add_div]
    apply add_le_add _ ih
    unfold allowance
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc
      _ ≤ weight p.2 * 1 := mul_le_mul_of_nonneg_left
        (DyadicBudget.theta_le_one p.2) (by unfold weight; positivity)
      _ = _ := mul_one _

theorem history_cert (K : ℕ) (hK : 0 < K) (q : A)
    {u : List A} {v : List (Item A)} (h : History K u v) :
    mass v = (u.length : ℝ) ∧
      0 ≤ (plainRank q u : ℝ) - estimate q v ∧
      (plainRank q u : ℝ) - estimate q v ≤ credit K v := by
  induction h with
  | empty => simp [mass,total,plainRank,estimate,credit]
  | leaf x =>
    by_cases hx : x ≤ q <;> simp [hx,mass,total,plainRank,estimate,credit,allowance,weight]
  | join _ _ ha hb =>
    rw [mass_append, estimate_append, credit_append, plainRank_append,List.length_append]
    push_cast
    obtain ⟨hm₁,hl₁,hu₁⟩ := ha
    obtain ⟨hm₂,hl₂,hu₂⟩ := hb
    exact ⟨by rw [hm₁,hm₂],by linarith,by linarith⟩
  | perm _ hp ih =>
    rw [show mass _ = mass _ from total_perm _ hp.symm,
        show estimate q _ = estimate q _ from total_perm _ hp.symm,
        show credit K _ = credit K _ from total_perm _ hp.symm]
    exact ih
  | @compact u pre post h B _ ho hlen ih =>
    obtain ⟨hm,hl,hu⟩ := ih
    simp only [mass, total_append, total_level_const, flatten_length, pickRight,
      List.length_map, Nat.cast_mul, Nat.cast_ofNat] at hm ⊢
    simp only [estimate_append,estimate_atLevel] at hl hu ⊢
    simp only [credit,total_append,total_level_const,flatten_length,pickRight,
      List.length_map] at hu ⊢
    have he := promotion_allowance K h hK
    push_cast at he
    rw [← hlen] at he
    have hw : weight (h+1) = 2 * weight h := by simp [weight,pow_succ,mul_comm]
    have hp := pair_compaction_rank q B ho
    have lo : (2*(plainRank q (pickRight B) : ℝ)) ≤ (plainRank q (flattenPairs B) : ℝ) := by
      exact_mod_cast hp.1
    have hi : (plainRank q (flattenPairs B) : ℝ) ≤ 2*(plainRank q (pickRight B) : ℝ) + 1 := by
      exact_mod_cast hp.2
    have hn : 0 ≤ weight h := by unfold weight; positivity
    have lo := mul_le_mul_of_nonneg_right lo hn
    have hi := mul_le_mul_of_nonneg_right hi hn
    simp only [pickRight] at lo hi
    push_cast at hu
    simp only [hw] at *
    constructor
    · linarith
    · constructor <;> linarith

/-- Arbitrary merge and compaction histories preserve a uniform deterministic
CDF error; the parameter K is independent of the input length. -/
theorem anytime_rank_error (K : ℕ) (hK : 0 < K) (q : A)
    {u : List A} {v : List (Item A)} (h : History K u v) :
    0 ≤ (plainRank q u : ℝ) - estimate q v ∧
      (plainRank q u : ℝ) - estimate q v ≤ (u.length : ℝ) / (2*K) := by
  obtain ⟨hm,hl,hu⟩ := history_cert K hK q h
  refine ⟨hl, hu.trans ?_⟩
  rw [← hm]
  exact credit_le_mass K hK v

omit [LinearOrder A] in
theorem firsts_in_flatten (B : List (A × A)) (p : A × A) (hp : p ∈ B) :
    p.1 ∈ flattenPairs B := by
  induction B with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [flattenPairs]
    · simp [flattenPairs,ih h]

theorem pairs_of_sorted {k : ℕ} (xs : List A) (h : xs.Pairwise (· ≤ ·))
    (hlen : xs.length = 2*k) :
    ∃ B, OrderedPairs B ∧ flattenPairs B = xs ∧ B.length = k := by
  induction k generalizing xs with
  | zero =>
    have xx : xs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    subst xs
    exact ⟨[], by simp [OrderedPairs], rfl, rfl⟩
  | succ k ih =>
    match xs with
    | [] => simp at hlen
    | [a] => simp at hlen; omega
    | a :: b :: zs =>
      have hlen' : zs.length = 2*k := by simp at hlen; omega
      obtain ⟨B,hB,hflat,hbl⟩ := ih zs h.tail.tail hlen'
      refine ⟨(a,b)::B, ⟨?_,?_⟩, ?_, by simp [hbl]⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact (List.pairwise_cons.mp h).1 b (by simp)
        · exact hB.1 p hp
      · refine List.pairwise_cons.mpr ⟨?_,hB.2⟩
        intro p hp
        have hf := firsts_in_flatten B p hp
        rw [hflat] at hf
        exact (List.pairwise_cons.mp h.tail).1 _ hf
      · simp [flattenPairs,hflat]

def levelItems (v : List (Item A)) (h : ℕ) : List (Item A) :=
  v.filter (fun p => decide (p.2 = h))

def Normal (K : ℕ) (v : List (Item A)) : Prop :=
  ∀ h, (levelItems v h).length < 2 * capacity K h

theorem shorten_overflow (K : ℕ) (hK : 0 < K) {u : List A} {v : List (Item A)}
    (hist : History K u v) (h : ℕ)
    (over : 2 * capacity K h ≤ (levelItems v h).length) :
    ∃ w, History K u w ∧ w.length < v.length := by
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
  refine ⟨[] ++ atLevel (h+1) (pickRight B) ++ tail, .compact prep ho hb, ?_⟩
  have hlenEq := hh.length_eq
  simp [tail,atLevel,flatten_length,pickRight] at hlenEq ⊢
  have bb : 0 < B.length := by rw [hb]; unfold capacity; exact Nat.mul_pos hK (DyadicBudget.denom_pos h)
  omega

/-- Every history can reach a finite normal form by eligible deterministic
compactions (a concrete implementation may always choose the lowest
overflowing level and the first full sorted block). -/
theorem history_normalize (K : ℕ) (hK : 0 < K) {u : List A} {v : List (Item A)}
    (hist : History K u v) : ∃ w, History K u w ∧ Normal K w := by
  classical
  induction hn : v.length using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases ok : Normal K v
    · exact ⟨v,hist,ok⟩
    · have ov : ∃ h, 2 * capacity K h ≤ (levelItems v h).length := by
        unfold Normal at ok
        simpa only [not_forall, not_lt] using ok
      obtain ⟨h,hh⟩ := ov
      obtain ⟨w,hw,hlen⟩ := shorten_overflow K hK hist h hh
      exact ih w.length (hn ▸ hlen) hw rfl

omit [LinearOrder A] in
theorem weight_le_mass_of_mem {p : Item A} {v : List (Item A)} (hp : p ∈ v) :
    weight p.2 ≤ mass v := by
  have nonneg (v : List (Item A)) : 0 ≤ mass v := by
    induction v with
    | nil => simp [mass,total]
    | cons p t ih =>
      change 0 ≤ weight p.2 + mass t
      have h : 0 ≤ weight p.2 := by unfold weight; positivity
      exact add_nonneg h ih
  induction v with
  | nil => simp at hp
  | cons x t ih =>
    change weight p.2 ≤ weight x.2 + mass t
    rcases List.mem_cons.mp hp with rfl | hp
    · linarith [nonneg t]
    · have hh : 0 ≤ weight x.2 := by unfold weight; positivity
      linarith [ih hp]

omit [LinearOrder A] in
theorem normal_count (K H : ℕ) {v : List (Item A)} (normal : Normal K v)
    (heights : ∀ p ∈ v, p.2 < H) :
    v.length ≤ H * (2 * capacity K H) := by
  induction H generalizing v with
  | zero =>
    cases v with
    | nil => simp
    | cons p t => exact (Nat.not_lt_zero p.2 (heights p (by simp))).elim
  | succ H ih =>
    let f := fun p : Item A => decide (p.2 = H)
    let rest := v.filter (fun p => !(f p))
    have sub : rest.Sublist v := List.filter_sublist
    have hnorm : Normal K rest := fun h =>
      lt_of_le_of_lt ((sub.filter _).length_le) (normal h)
    have hh (p : Item A) (hp : p ∈ rest) : p.2 < H := by
      have up : p.2 < H+1 := heights p (List.mem_filter.mp hp).1
      have neq : p.2 ≠ H := by simpa [f] using (List.mem_filter.mp hp).2
      omega
    have hr := ih hnorm hh
    have hn := (normal H).le
    have eq := (List.filter_append_perm f v).length_eq
    change ((levelItems v H) ++ rest).length = v.length at eq
    rw [List.length_append] at eq
    have mon : capacity K H ≤ capacity K (H+1) :=
      Nat.mul_le_mul_left _ (DyadicBudget.denom_mono (by omega))
    rw [← eq, Nat.succ_mul, Nat.add_comm ((levelItems v H).length)]
    exact add_le_add
      (le_trans hr (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mon)))
      (le_trans hn (Nat.mul_le_mul_left _ mon))

/-- A normalized arbitrary merge history needs only quasi-quadratic logarithmic
many words, with the cutoff H set solely by the actual mass (not in advance). -/
theorem anytime_space (K : ℕ) (hK : 0 < K) {u : List A} {v : List (Item A)}
    (hist : History K u v) (normal : Normal K v) :
    v.length ≤ (u.length.log2+1) * (2 * capacity K (u.length.log2+1)) := by
  apply normal_count K _ normal
  intro p hp
  have hm := (history_cert K hK p.1 hist).1
  have w := weight_le_mass_of_mem hp
  rw [hm] at w
  have wN : 2 ^ p.2 ≤ u.length := by unfold weight at w; exact_mod_cast w
  have wp : 0 < 2 ^ p.2 := by positivity
  have nz : u.length ≠ 0 := by omega
  have bound : u.length < 2^(u.length.log2+1) :=
    (Nat.log2_lt nz).mp (by omega)
  by_contra! hh
  have hc : 2^(u.length.log2+1) ≤ 2^p.2 := Nat.pow_le_pow_right (by decide) hh
  omega

/-- Explicit O(K H² (log H)²) comparison-word bound for the dyadic schedule. -/
theorem anytime_dyadic_space (K : ℕ) (hK : 0 < K)
    {u : List A} {v : List (Item A)} (hist : History K u v) (normal : Normal K v) :
    let H := u.length.log2 + 1
    let J := (H+1).log2
    v.length ≤ H * (2 * (K * ((H+1) * (J+1) * (J+2)))) := by
  dsimp
  apply le_trans (anytime_space K hK hist normal)
  unfold capacity DyadicBudget.denom
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  exact (DyadicBudget.pivot_interval _).1

def rankBy (p : A → Prop) [DecidablePred p] : List A → ℕ
  | [] => 0
  | x :: t => (if p x then 1 else 0) + rankBy p t

omit [LinearOrder A] in
theorem rankBy_congr (p s : A → Prop) [DecidablePred p] [DecidablePred s]
    (u : List A) (cong : ∀ a ∈ u, p a ↔ s a) : rankBy p u = rankBy s u := by
  induction u with
  | nil => rfl
  | cons x xs ih =>
    have hx := cong x (by simp)
    simp only [rankBy, hx, ih (fun a ha => cong a (by simp [ha]))]

omit [LinearOrder A] in
theorem rankBy_false (u : List A) : rankBy (fun _ => False) u = 0 := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [rankBy,ih]

theorem rankBy_le (q : A) (u : List A) : rankBy (· ≤ q) u = plainRank q u := by
  induction u with
  | nil => rfl
  | cons a t ih => simp [rankBy,plainRank,ih]

def estimateBy (p : A → Prop) [DecidablePred p] : List (Item A) → ℝ :=
  total (fun x h => if p x then weight h else 0)

omit [LinearOrder A] in
theorem estimateBy_congr (p s : A → Prop) [DecidablePred p] [DecidablePred s]
    (v : List (Item A)) (cong : ∀ a ∈ v, p a.1 ↔ s a.1) :
    estimateBy p v = estimateBy s v := by
  unfold estimateBy total
  congr 1
  exact List.map_congr_left (fun a ha => by simp [cong a ha])

omit [LinearOrder A] in
theorem estimateBy_false (v : List (Item A)) :
    estimateBy (fun _ => False) v = 0 := by
  induction v with
  | nil => simp [estimateBy,total]
  | cons x xs ih => simp [estimateBy,total] at ih ⊢

theorem estimate_eq_mass_of_largest (x : A) (v : List (Item A))
    (h : ∀ a ∈ v, a.1 ≤ x) : estimate x v = mass v := by
  unfold estimate mass total
  congr 1
  exact List.map_congr_left (fun a ha => by simp [h a ha])

theorem exists_past_cut (xs : List A) (x : A) :
    (∀ a ∈ xs, ¬ a < x) ∨ ∃ q ∈ xs, q < x ∧
      ∀ a ∈ xs, (a < x ↔ a ≤ q) := by
  classical
  let p := xs.toFinset.filter (· < x)
  by_cases hp : p.Nonempty
  · let q := p.max' hp
    have hq : q ∈ p := p.max'_mem hp
    obtain ⟨hs,hlt⟩ := Finset.mem_filter.mp hq
    refine .inr ⟨q,List.mem_toFinset.mp hs,hlt,?_⟩
    intro a ha
    exact ⟨fun hh => p.le_max' a (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha, hh⟩),
      fun ha => ha.trans_lt hlt⟩
  · refine .inl (fun a ha hh => ?_)
    exact hp ⟨a,Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha,hh⟩⟩

/-- The same deterministic error guarantee holds for queries strictly below a key,
including when that key is the least member of the finite support. -/
theorem anytime_strict_error (K : ℕ) (hK : 0 < K) (x : A)
    {u : List A} {v : List (Item A)} (hist : History K u v) :
    (rankBy (· < x) u : ℝ) - estimateBy (· < x) v ≤ (u.length : ℝ)/(2*K) := by
  let w := u ++ v.map Prod.fst
  rcases exists_past_cut w x with hzero | ⟨q, _, _, hq⟩
  · have l := rankBy_congr (· < x) (fun _ => False) u
      (fun a ha => iff_false_intro (hzero a (List.mem_append_left _ ha)))
    have r := estimateBy_congr (· < x) (fun _ => False) v
      (fun a ha => iff_false_intro (hzero a.1 (List.mem_append_right _ (List.mem_map_of_mem ha))))
    rw [l, r, rankBy_false, estimateBy_false]
    simp only [Nat.cast_zero, sub_zero]
    positivity
  · have l := rankBy_congr (· < x) (· ≤ q) u
      (fun a ha => hq a (List.mem_append_left _ ha))
    have r := estimateBy_congr (· < x) (· ≤ q) v
      (fun a ha => hq a.1 (List.mem_append_right _ (List.mem_map_of_mem ha)))
    rw [l, r, rankBy_le]
    exact (anytime_rank_error K hK q hist).2

omit [LinearOrder A] in
theorem right_in_flatten (B : List (A × A)) (p : A × A) (hp : p ∈ B) :
    p.2 ∈ flattenPairs B := by
  induction B with
  | nil => simp at hp
  | cons x xs ih =>
    rcases List.mem_cons.mp hp with rfl | h
    · simp [flattenPairs]
    · simp [flattenPairs,ih h]

/-- Compaction stores only original keys; it never fabricates a key. -/
theorem history_keys (K : ℕ) {u : List A} {v : List (Item A)}
    (hist : History K u v) : ∀ x ∈ v.map Prod.fst, x ∈ u := by
  induction hist with
  | empty => simp
  | leaf x => simp
  | join _ _ ha hb =>
    intro x hx
    rw [List.map_append,List.mem_append] at hx
    exact hx.elim (fun h => List.mem_append_left _ (ha x h))
      (fun h => List.mem_append_right _ (hb x h))
  | perm _ hp ih =>
    intro x hx
    exact ih x ((hp.map Prod.fst).mem_iff.mpr hx)
  | @compact u pre post h B _ ho hn ih =>
    intro x hx
    have he (l : List A) (n : ℕ) : (atLevel n l).map Prod.fst = l := by
      simp [atLevel,List.map_map,Function.comp_def]
    simp only [List.map_append,he,List.mem_append] at hx
    apply ih x
    simp only [List.map_append,he,List.mem_append]
    rcases hx with (h | h) | h
    · exact .inl (.inl h)
    · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
      exact .inl (.inr (right_in_flatten B p hp))
    · exact .inr h

/-- For a nonzero requested rank r, the smallest retained key whose weighted
cumulative count reaches r is a tie-aware approximate inverse quantile. -/
theorem anytime_inverse_quantile (K : ℕ) (hK : 0 < K)
    {u : List A} {v : List (Item A)} (hist : History K u v)
    (r : ℝ) (hr : 0 < r) (hn : r ≤ (u.length : ℝ)) :
    ∃ x ∈ v.map Prod.fst, x ∈ u ∧
      r ≤ estimate x v ∧
      (∀ a ∈ v.map Prod.fst, r ≤ estimate a v → x ≤ a) ∧
      r ≤ (plainRank x u : ℝ) ∧
      (rankBy (· < x) u : ℝ) < r + (u.length : ℝ)/(2*K) := by
  classical
  let w := v.map Prod.fst
  have nempty : w ≠ [] := by
    intro h
    have len : v.length = 0 := by simpa [w] using congrArg List.length h
    have empty : v = [] := List.length_eq_zero_iff.mp len
    have hmass := (history_cert K hK (A := A) (Classical.choice (by
      have : u ≠ [] := by intro he; simp [he] at hn; linarith
      cases u with
      | nil => contradiction
      | cons x _ => exact ⟨x⟩)) hist).1
    rw [empty] at hmass
    simp [mass,total] at hmass
    linarith
  have wn : w.toFinset.Nonempty := by
    cases hw : w with
    | nil => exact (nempty hw).elim
    | cons z t => exact ⟨z, List.mem_toFinset.mpr (by simp [hw])⟩
  let z := w.toFinset.max' wn
  have hz : z ∈ w.toFinset := w.toFinset.max'_mem wn
  have all_le (p : Item A) (hp : p ∈ v) : p.1 ≤ z :=
    w.toFinset.le_max' p.1 (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
  have hzPass : r ≤ estimate z v := by
    rw [estimate_eq_mass_of_largest _ _ all_le, (history_cert K hK z hist).1]
    exact hn
  let s := w.toFinset.filter (fun a => r ≤ estimate a v)
  have sn : s.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,hzPass⟩⟩
  let x := s.min' sn
  have xm : x ∈ s := s.min'_mem sn
  obtain ⟨hx, hp⟩ := Finset.mem_filter.mp xm
  have hmin : ∀ a ∈ w, r ≤ estimate a v → x ≤ a := fun a ha hb =>
    s.min'_le a (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ha,hb⟩)
  refine ⟨x,List.mem_toFinset.mp hx,history_keys K hist x (List.mem_toFinset.mp hx),hp,hmin,?_,?_⟩
  · linarith [(anytime_rank_error K hK x hist).1]
  · have hs : estimateBy (· < x) v < r := by
      rcases exists_past_cut w x with h | ⟨q, hq, hlt, he⟩
      · have eq := estimateBy_congr (· < x) (fun _ => False) v
          (fun a ha => iff_false_intro (h a.1 (List.mem_map_of_mem ha)))
        rwa [eq,estimateBy_false]
      · have eq := estimateBy_congr (· < x) (· ≤ q) v
          (fun a ha => he a.1 (List.mem_map_of_mem ha))
        rw [eq]
        exact lt_of_not_ge (fun hv => not_le_of_gt hlt (hmin q hq hv))
    linarith [anytime_strict_error K hK x hist]

theorem rank_nodup_at_key (u : List A) (x : A) (hnd : u.Nodup) (hx : x ∈ u) :
    plainRank x u = rankBy (· < x) u + 1 := by
  induction u with
  | nil => simp at hx
  | cons a u ih =>
    have htail := hnd.tail
    rcases List.mem_cons.mp hx with rfl | hm
    · have hcon := rankBy_congr (· ≤ x) (· < x) u (fun b hb =>
        ⟨fun hh => lt_of_le_of_ne hh (fun h => (List.nodup_cons.mp hnd).1 (h ▸ hb)), le_of_lt⟩)
      rw [rankBy_le] at hcon
      simp [plainRank,rankBy,hcon,Nat.add_comm]
    · have hne : a ≠ x := fun he => (List.nodup_cons.mp hnd).1 (he.symm ▸ hm)
      have hcond : a ≤ x ↔ a < x := ⟨fun h => lt_of_le_of_ne h hne, le_of_lt⟩
      simp [plainRank,rankBy,hcond,ih htail hm,Nat.add_assoc]

/-- The comparison-model paper's distinct-key, zero-based rank convention.
The additive one accounts only for converting the integer target to a CDF
crossing; equivalently the zero-based additive error is at most ceil(n/(2K)). -/
theorem anytime_distinct_zero_based_quantile (K : ℕ) (hK : 0 < K)
    {u : List A} {v : List (Item A)} (hist : History K u v)
    (hnd : u.Nodup) (t : ℕ) (ht : t < u.length) :
    ∃ x ∈ u, t ≤ rankBy (· < x) u ∧
      (rankBy (· < x) u : ℝ) < (t : ℝ) + 1 + (u.length : ℝ)/(2*K) := by
  have ht' : t + 1 ≤ u.length := ht
  obtain ⟨x,_,hx,_,_,he,hu⟩ :=
    anytime_inverse_quantile K hK hist ((t : ℝ)+1) (by positivity) (by exact_mod_cast ht')
  refine ⟨x,hx,?_,hu⟩
  rw [rank_nodup_at_key u x hnd hx] at he
  exact_mod_cast (show (t : ℝ) ≤ (rankBy (· < x) u : ℝ) from by push_cast at he; linarith)

#print axioms anytime_distinct_zero_based_quantile
#print axioms anytime_inverse_quantile
#print axioms anytime_dyadic_space
#print axioms anytime_space
#print axioms history_normalize
#print axioms anytime_rank_error
#print axioms pair_compaction_rank
end DyadicCompactor
