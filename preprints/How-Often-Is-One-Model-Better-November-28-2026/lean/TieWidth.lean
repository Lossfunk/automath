import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

abbrev Outcome := Fin 4

structure OutcomeLaw (T : Type*) where
  mass : T → Outcome → ℝ
  nonneg : ∀ i o, 0 ≤ mass i o
  total : ∀ i, ∑ o, mass i o = 1

variable {T : Type*}

def pairedMean (p : OutcomeLaw T) (i : T) : ℝ := p.mass i 0 - p.mass i 1
def discordance (p : OutcomeLaw T) (i : T) : ℝ := p.mass i 0 + p.mass i 1

/-- One fresh paired draw at each internal node, with task selection
permitted to depend on every preceding outcome. -/
inductive PairTree (T Y : Type*)
  | stop (y : Y)
  | sample (i : T) (next : Outcome → PairTree T Y)

namespace PairTree

variable {Y : Type*}

def Capped (t : PairTree T Y) (B : ℕ) : Prop :=
  match t with
  | .stop _ => True
  | .sample _ next => 0 < B ∧ ∀ o, Capped (next o) (B-1)

def expect (p : OutcomeLaw T) (f : Y → ℝ) : PairTree T Y → ℝ
  | .stop y => f y
  | .sample i next => ∑ o, p.mass i o * expect p f (next o)

theorem expect_bounds (p : OutcomeLaw T) (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (t : PairTree T Y) : 0 ≤ expect p f t ∧ expect p f t ≤ 1 := by
  induction t with
  | stop y => exact hf y
  | sample i next ih =>
    refine ⟨Finset.sum_nonneg (fun o _ => mul_nonneg (p.nonneg i o) (ih o).1), ?_⟩
    change (∑ o, p.mass i o * expect p f (next o)) ≤ 1
    rw [← p.total i]
    exact Finset.sum_le_sum fun o _ => mul_le_of_le_one_right (p.nonneg i o) (ih o).2

theorem expect_mono (p : OutcomeLaw T) (f g : Y → ℝ) (h : ∀ y, f y ≤ g y) (t : PairTree T Y) :
    expect p f t ≤ expect p g t := by
  induction t with
  | stop y => exact h y
  | sample i next ih =>
    exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih o) (p.nonneg i o)

theorem expect_const (p : OutcomeLaw T) (c : ℝ) (t : PairTree T Y) : expect p (fun _ => c) t = c := by
  induction t with
  | stop y => rfl
  | sample i next ih =>
    simp only [expect, ih, ← Finset.sum_mul, p.total i, one_mul]

theorem expect_add (p : OutcomeLaw T) (f g : Y → ℝ) (t : PairTree T Y) :
    expect p (fun y => f y + g y) t = expect p f t + expect p g t := by
  induction t with
  | stop y => rfl
  | sample i next ih => simp only [expect, ih, mul_add, Finset.sum_add_distrib]

theorem transfer (p q : OutcomeLaw T) (e : ℝ) (he : 0 ≤ e)
    (h : ∀ i (z : Outcome → ℝ), (∀ o, 0 ≤ z o ∧ z o ≤ 1) →
      (∑ o, q.mass i o * z o) ≤ (∑ o, p.mass i o * z o) + e)
    (f : Y → ℝ) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (t : PairTree T Y) (B : ℕ) (ht : t.Capped B) :
    expect q f t ≤ expect p f t + (B:ℝ)*e := by
  induction t generalizing B with
  | stop y => exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg B) he)
  | sample i next ih =>
    obtain ⟨hB, hr⟩ := ht
    have hh : ((B-1:ℕ):ℝ)+1 = (B:ℝ) := by
      exact_mod_cast (show B-1+1=B by omega)
    calc
      _ ≤ (∑ o, q.mass i o * (expect p f (next o) + ((B-1:ℕ):ℝ)*e)) :=
        Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih o _ (hr o)) (q.nonneg i o)
      _ = (∑ o, q.mass i o * expect p f (next o)) + ((B-1:ℕ):ℝ)*e := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, q.total i, one_mul]
      _ ≤ _ := by
        have hs := h i (fun o => expect p f (next o)) (fun o => expect_bounds p f hf (next o))
        change _ ≤ (∑ o, p.mass i o * expect p f (next o)) + _
        rw [← hh, add_mul, one_mul]
        linarith

end PairTree

def shiftWeight (s : ℝ) (o : Outcome) : ℝ := (if o=0 then s else 0) - (if o=1 then s else 0)

theorem shiftWeight_sum (s : ℝ) : ∑ o, shiftWeight s o = 0 := by
  classical
  unfold shiftWeight
  rw [Finset.sum_sub_distrib]
  simp

def perturb (p : OutcomeLaw T) (change : T → Prop) (s : ℝ) (hs : 0 ≤ s)
    (slack : ∀ i, change i → s ≤ p.mass i 1) : OutcomeLaw T where
  mass i o := open Classical in p.mass i o + if change i then shiftWeight s o else 0
  nonneg := by
    intro i o
    classical
    by_cases h : change i
    · by_cases h1 : o = 1
      · subst o
        simpa [h,shiftWeight,add_sub_assoc] using sub_nonneg.mpr (slack i h)
      · simp [h,h1,shiftWeight]; exact add_nonneg (p.nonneg _ _) (by split_ifs <;> positivity)
    · simp [h,p.nonneg]
  total := by
    intro i
    classical
    rw [Finset.sum_add_distrib]
    by_cases h : change i <;> simp [h, p.total, shiftWeight_sum]

theorem perturb_discordance (p : OutcomeLaw T) (change : T → Prop) (s : ℝ) (hs : 0 ≤ s)
    (slack : ∀ i, change i → s ≤ p.mass i 1) (i : T) :
    discordance (perturb p change s hs slack) i = discordance p i := by
  by_cases h : change i <;> simp [discordance,perturb,h,shiftWeight]
  all_goals ring

theorem perturb_mean (p : OutcomeLaw T) (change : T → Prop) (s : ℝ) (hs : 0 ≤ s)
    (slack : ∀ i, change i → s ≤ p.mass i 1) (i : T) :
    pairedMean (perturb p change s hs slack) i = pairedMean p i + (open Classical in if change i then 2*s else 0) := by
  by_cases h : change i <;> simp [pairedMean,perturb,h,shiftWeight]
  all_goals ring

theorem perturb_test (p : OutcomeLaw T) (change : T → Prop) (s : ℝ) (hs : 0 ≤ s)
    (slack : ∀ i, change i → s ≤ p.mass i 1) (i : T)
    (z : Outcome → ℝ) (hz : ∀ o, 0 ≤ z o ∧ z o ≤ 1) :
    (∑ o, (perturb p change s hs slack).mass i o * z o) ≤ (∑ o, p.mass i o * z o) + s := by
  classical
  by_cases h : change i
  · simp only [perturb,h,if_true,add_mul,Finset.sum_add_distrib,shiftWeight,sub_mul,Finset.sum_sub_distrib]
    simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    have h₀ := mul_le_of_le_one_right hs (hz 0).2
    have h₁ := mul_nonneg hs (hz 1).1
    linarith
  · simp [perturb,h,hs]


variable [Fintype T]

def prevalence (w : T → ℝ) (τ : ℝ) (p : OutcomeLaw T) : ℝ :=
  open Classical in ∑ i, if τ < pairedMean p i then w i else 0

def tieMass (w : T → ℝ) (τ : ℝ) (p : OutcomeLaw T) : ℝ :=
  open Classical in ∑ i, if pairedMean p i = τ then w i else 0

theorem prevalence_shift_ties (p : OutcomeLaw T) (w : T → ℝ) (τ s : ℝ) (hs : 0 < s)
    (hslack : ∀ i, pairedMean p i = τ → s ≤ p.mass i 1) :
    prevalence w τ (perturb p (fun i => pairedMean p i = τ) s hs.le hslack) =
      prevalence w τ p + tieMass w τ p := by
  classical
  unfold prevalence tieMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [perturb_mean]
  by_cases h : pairedMean p i = τ
  · have hpos : τ < τ + 2*s := by linarith
    simp [h,hpos]
  · simp [h]

abbrev Interval := ℝ × ℝ
def covers (θ : ℝ) (y : Interval) : Prop := y.1 ≤ θ ∧ θ ≤ y.2
def bandWidth (y : Interval) : ℝ := y.2-y.1
def ind {Y : Type*} (e : Y → Prop) (y : Y) : ℝ := open Classical in if e y then 1 else 0

theorem ind_bounds {Y : Type*} (e : Y → Prop) (y : Y) : 0 ≤ ind e y ∧ ind e y ≤ 1 := by
  classical
  by_cases h : e y <;> simp [ind,h]

variable {S : Type*} [Fintype S]

def probability (weights : S → ℝ) (t : S → PairTree T Interval) (p : OutcomeLaw T)
    (e : Interval → Prop) : ℝ :=
  ∑ k, weights k * (t k).expect p (ind e)

omit [Fintype T] in
theorem probability_transfer (weights : S → ℝ) (hw : ∀ k, 0 ≤ weights k)
    (hw1 : (∑ k, weights k) = 1)
    (t : S → PairTree T Interval) (p q : OutcomeLaw T) (e : ℝ) (he : 0 ≤ e)
    (h : ∀ i (z : Outcome → ℝ), (∀ o, 0 ≤ z o ∧ z o ≤ 1) →
      (∑ o, q.mass i o * z o) ≤ (∑ o, p.mass i o * z o) + e)
    (E : Interval → Prop) (B : ℕ) (ht : ∀ k, (t k).Capped B) :
    probability weights t q E ≤ probability weights t p E + (B:ℝ)*e := by
  unfold probability
  calc
    _ ≤ ∑ k, weights k * ((t k).expect p (ind E) + (B:ℝ)*e) :=
      Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (PairTree.transfer p q e he h _ (ind_bounds E) _ B (ht k)) (hw k)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib,← Finset.sum_mul,hw1,one_mul]

omit [Fintype T] in
theorem interval_union_width (weights : S → ℝ) (hw : ∀ k, 0 ≤ weights k)
    (hw1 : (∑ k, weights k) = 1) (t : S → PairTree T Interval) (p : OutcomeLaw T)
    (x y : ℝ) :
    probability weights t p (covers x) + probability weights t p (covers y) ≤
      1 + probability weights t p (fun r => y-x ≤ bandWidth r) := by
  classical
  have hh (r : Interval) :
      ind (covers x) r + ind (covers y) r ≤
        1 + ind (fun r => y-x ≤ bandWidth r) r := by
    by_cases h₁ : covers x r <;> by_cases h₂ : covers y r
    · have h : y-x ≤ bandWidth r := by unfold bandWidth; linarith [h₁.1,h₂.2]
      simp [ind,h₁,h₂,h]
    · simpa [ind,h₁,h₂] using (ind_bounds (fun r => y-x ≤ bandWidth r) r).1
    · simpa [ind,h₁,h₂] using (ind_bounds (fun r => y-x ≤ bandWidth r) r).1
    · have h := (ind_bounds (fun r => y-x ≤ bandWidth r) r).1
      have ha : ind (covers x) r = 0 := by simp [ind,h₁]
      have hb : ind (covers y) r = 0 := by simp [ind,h₂]
      rw [ha,hb]
      linarith only [h]
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ (Finset.univ : Finset S)) =>
    mul_le_mul_of_nonneg_left (PairTree.expect_mono p _ _ hh (t k)) (hw k))
  simpa only [probability, PairTree.expect_add, PairTree.expect_const, mul_add, mul_one,
    Finset.sum_add_distrib, hw1] using hsum

/-- Any interval valid throughout the class with the same task-wise discordance
has unavoidable width at exact ties. Seed choice and task selection may be adaptive
in the sense of a finite random mixture of fully adaptive outcome trees. -/
theorem exact_tie_width (p : OutcomeLaw T) (w : T → ℝ) (τ δ c : ℝ) (hc : 0 < c)
    (hslack : ∀ i, pairedMean p i = τ → c ≤ p.mass i 1)
    (weights : S → ℝ) (hw : ∀ k, 0 ≤ weights k) (hw1 : (∑ k, weights k) = 1)
    (t : S → PairTree T Interval) (B : ℕ) (ht : ∀ k, (t k).Capped B)
    (hcover : ∀ q : OutcomeLaw T, (∀ i, discordance q i = discordance p i) →
      1-δ ≤ probability weights t q (covers (prevalence w τ q))) :
    1-2*δ ≤ probability weights t p (fun r => tieMass w τ p ≤ bandWidth r) := by
  let x := prevalence w τ p
  let m := tieMass w τ p
  let y := x + m
  have h₀ : 1-δ ≤ probability weights t p (covers x) := hcover p fun _ => rfl
  have h₁ : 1-δ ≤ probability weights t p (covers y) := by
    by_contra! hbad
    let gap := (1-δ) - probability weights t p (covers y)
    have hg : 0 < gap := sub_pos.mpr hbad
    let s := min c (gap/(2*((B:ℝ)+1)))
    have hpositive : 0 < s := lt_min hc (div_pos hg (by positivity))
    have hs : ∀ i, pairedMean p i = τ → s ≤ p.mass i 1 :=
      fun i hi => (min_le_left _ _).trans (hslack i hi)
    let q := perturb p (fun i => pairedMean p i = τ) s hpositive.le hs
    have hq := hcover q (perturb_discordance p _ s hpositive.le hs)
    rw [show prevalence w τ q = y from prevalence_shift_ties p w τ s hpositive hs] at hq
    have htr := probability_transfer weights hw hw1 t p q s hpositive.le
      (perturb_test p _ s hpositive.le hs) (covers y) B ht
    have hb : (B:ℝ)*s < gap := by
      have h : s ≤ gap/(2*((B:ℝ)+1)) := min_le_right _ _
      have hh := (le_div_iff₀ (show 0 < 2*((B:ℝ)+1) by positivity)).mp h
      nlinarith only [hh,hpositive]
    dsimp only [gap] at hb
    linarith only [hq,htr,hb]
  have hx := interval_union_width weights hw hw1 t p x y
  have he : y-x=m := by dsimp only [y]; ring
  rw [he] at hx
  linarith only [h₀,h₁,hx]

theorem finite_pos_floor {A : Type*} [Fintype A] (f : A → ℝ) (h : ∀ a, 0 < f a) :
    ∃ c : ℝ, 0 < c ∧ ∀ a, c ≤ f a := by
  classical
  have hb (s : Finset A) : ∃ c : ℝ, 0 < c ∧ ∀ a ∈ s, c ≤ f a := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨c,hp,hc⟩ := ih
      refine ⟨min c (f a), lt_min hp (h a), ?_⟩
      intro b hbs
      rcases Finset.mem_insert.mp hbs with rfl | hb
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hc b hb)
  obtain ⟨c,hp,hc⟩ := hb Finset.univ
  exact ⟨c,hp,fun a => hc a (Finset.mem_univ a)⟩

theorem exact_tie_width_finite (p : OutcomeLaw T) (w : T → ℝ) (τ δ : ℝ)
    (htie : ∀ i, pairedMean p i = τ → 0 < p.mass i 1)
    (weights : S → ℝ) (hw : ∀ k, 0 ≤ weights k) (hw1 : (∑ k, weights k) = 1)
    (t : S → PairTree T Interval) (B : ℕ) (ht : ∀ k, (t k).Capped B)
    (hcover : ∀ q : OutcomeLaw T, (∀ i, discordance q i = discordance p i) →
      1-δ ≤ probability weights t q (covers (prevalence w τ q))) :
    1-2*δ ≤ probability weights t p (fun r => tieMass w τ p ≤ bandWidth r) := by
  classical
  let f (i : T) := if pairedMean p i = τ then p.mass i 1 else 1
  have hf (i : T) : 0 < f i := by
    by_cases h : pairedMean p i = τ
    · simpa [f,h] using htie i h
    · simp [f,h]
  obtain ⟨c,hc,hf'⟩ := finite_pos_floor f hf
  exact exact_tie_width p w τ δ c hc (fun i h => by simpa [f,h] using hf' i)
    weights hw hw1 t B ht hcover

end PairedDiscordance
#print axioms PairedDiscordance.exact_tie_width

#print axioms PairedDiscordance.exact_tie_width_finite
