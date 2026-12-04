import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Card
import Mathlib.Order.Monotone.Basic

namespace Transit
variable {K : Type*} [DecidableEq K]

structure Profile (K : Type*) where
  base : ℕ
  keys : Finset K
  raw : K → ℕ
  strict : ∀ k ∈ keys, base < raw k

namespace Profile

def eval (p : Profile K) (k : K) := if k ∈ p.keys then p.raw k else p.base

@[simp] theorem eval_other (p : Profile K) (k : K) (h : k ∉ p.keys) :
    p.eval k = p.base := if_neg h

theorem base_le (p : Profile K) (k : K) : p.base ≤ p.eval k := by
  by_cases h : k ∈ p.keys
  · simp [eval, h, (p.strict k h).le]
  · simp [eval, h]

theorem mem_iff (p : Profile K) (k : K) : k ∈ p.keys ↔ p.base < p.eval k := by
  by_cases h : k ∈ p.keys
  · simp [eval, h, p.strict k h]
  · simp [eval, h]

def trim (b : ℕ) (s : Finset K) (val : K → ℕ) : Profile K :=
  ⟨b, s.filter (fun k => b < val k), val, by simp +contextual⟩

theorem trim_sound (b : ℕ) (s : Finset K) (val : K → ℕ)
    (hlo : ∀ k, b ≤ val k) (hmiss : ∀ k ∉ s, val k = b) (k : K) :
    (trim b s val).eval k = val k := by
  by_cases hk : k ∈ s
  · by_cases he : b < val k
    · simp [eval, trim, hk, he]
    · have e : val k = b := le_antisymm (le_of_not_gt he) (hlo k)
      simp [eval, trim, e]
  · simp [eval, trim, hk, hmiss k hk]

def const (n : ℕ) : Profile K := ⟨n, ∅, fun _ => n, by simp⟩

@[simp] theorem eval_const (n : ℕ) (k : K) : (const n).eval k = n := by
  simp [const, eval]

def meet (p q : Profile K) : Profile K :=
  trim (min p.base q.base) (if p.base ≤ q.base then p.keys else q.keys)
    (fun k => min (p.eval k) (q.eval k))

@[simp] theorem meet_sound (p q : Profile K) (k : K) :
    (meet p q).eval k = min (p.eval k) (q.eval k) := by
  unfold meet
  apply trim_sound
  · intro j
    exact min_le_min (p.base_le j) (q.base_le j)
  · intro j hj
    by_cases h : p.base ≤ q.base
    · simp only [h, if_pos] at hj
      rw [eval_other p j hj, min_eq_left h, min_eq_left (h.trans (q.base_le j))]
    · simp only [h, if_false] at hj
      have g := le_of_not_ge h
      rw [eval_other q j hj, min_eq_right g, min_eq_right (g.trans (p.base_le j))]

theorem meet_keys (p q : Profile K) :
    (meet p q).keys ⊆ (if p.base ≤ q.base then p.keys else q.keys) := by
  intro k hk
  exact (Finset.mem_filter.mp hk).1

theorem meet_equal_keys (p q : Profile K) (he : p.base = q.base) (k : K) :
    k ∈ (meet p q).keys ↔ k ∈ p.keys ∧ k ∈ q.keys := by
  rw [mem_iff, meet_sound]
  change min p.base q.base < min (p.eval k) (q.eval k) ↔ _
  rw [he, min_self, lt_min_iff, ← he, ← mem_iff, he, ← mem_iff]

def map (p : Profile K) (f : ℕ → ℕ) : Profile K :=
  trim (f p.base) p.keys (fun k => f (p.eval k))

@[simp] theorem map_sound (p : Profile K) (f : ℕ → ℕ) (hf : Monotone f) (k : K) :
    (p.map f).eval k = f (p.eval k) := by
  unfold map
  apply trim_sound
  · intro j
    exact hf (p.base_le j)
  · intro j hj
    rw [eval_other p j hj]

theorem map_keys (p : Profile K) (f : ℕ → ℕ) : (p.map f).keys ⊆ p.keys :=
  fun _ h => (Finset.mem_filter.mp h).1

def ban (p : Profile K) (t : K) (top : ℕ) : Profile K :=
  trim p.base (insert t p.keys) (fun k => if k = t then max top (p.eval k) else p.eval k)

@[simp] theorem ban_sound (p : Profile K) (t : K) (top : ℕ) (k : K) :
    (p.ban t top).eval k = if k = t then max top (p.eval k) else p.eval k := by
  unfold ban
  apply trim_sound
  · intro j
    split <;> rename_i h
    · exact (p.base_le j).trans (le_max_right _ _)
    · exact p.base_le j
  · intro j hj
    simp only [Finset.mem_insert, not_or] at hj
    simp [hj.1, eval_other p j hj.2]

theorem ban_keys (p : Profile K) (t : K) (top : ℕ) :
    (p.ban t top).keys ⊆ insert t p.keys :=
  fun _ h => (Finset.mem_filter.mp h).1

end Profile

open Profile

def threshold (top deadline yes : ℕ) (x : ℕ) := if x ≤ deadline then yes else top

theorem threshold_mono (top d a : ℕ) (h : a ≤ top) :
    Monotone (threshold top d a) := by
  intro i j hu
  by_cases hj : j ≤ d
  · simp [threshold, hj, hu.trans hj]
  · by_cases hi : i ≤ d <;> simp [threshold, hi, hj, h]

structure Edge (K : Type*) where
  src : ℕ
  dst : ℕ
  trip : K
  board : Bool
  drop : Bool
  depart : ℕ
  arrive : ℕ

structure Table (K : Type*) where
  stop : ℕ → Profile K
  ride : K → Profile K

structure Dense (K : Type*) where
  stop : ℕ → ℕ
  ride : K → ℕ

def project (s : Table K) (k : K) : Dense K :=
  ⟨fun i => (s.stop i).eval k, fun t => (s.ride t).eval k⟩

def update {I V} [DecidableEq I] (f : I → V) (x : I) (v : V) :=
  fun y => if y = x then v else f y

theorem map_update {I V W} [DecidableEq I] (f : I → V) (x : I) (v : V)
    (g : V → W) (i : I) : g (update f x v i) = update (fun j => g (f j)) x (g v) i := by
  unfold update
  split <;> rfl

def sparseStep (top : ℕ) (wait : ℕ → ℕ) (s : Table K) (e : Edge K) : Table K :=
  let aboard := (if e.board then
    (s.ride e.trip).meet ((s.stop e.src).map (fun t => threshold top e.depart 0 (t + wait e.src)))
      else s.ride e.trip).ban e.trip top
  ⟨if e.drop then update s.stop e.dst
      ((s.stop e.dst).meet (aboard.map (threshold top 0 e.arrive))) else s.stop,
    update s.ride e.trip aboard⟩

def denseStep (top : ℕ) (wait : ℕ → ℕ) (s : Dense K) (k : K) (e : Edge K) : Dense K :=
  let b := if e.board then min (s.ride e.trip) (threshold top e.depart 0 (s.stop e.src + wait e.src))
      else s.ride e.trip
  let aboard := if k = e.trip then max top b else b
  ⟨if e.drop then update s.stop e.dst
      (min (s.stop e.dst) (threshold top 0 e.arrive aboard)) else s.stop,
    update s.ride e.trip aboard⟩

theorem step_sound (top : ℕ) (wait : ℕ → ℕ) (s : Table K) (e : Edge K) (k : K) (h : e.arrive ≤ top) :
    project (sparseStep top wait s e) k = denseStep top wait (project s k) k e := by
  have h₁ : Monotone (fun t => threshold top e.depart 0 (t + wait e.src)) := by
    intro i j hij
    exact threshold_mono _ _ _ (Nat.zero_le _) (Nat.add_le_add_right hij (wait e.src))
  have h₂ := threshold_mono top 0 e.arrive h
  cases hb : e.board <;> cases hd : e.drop <;>
    simp [project, sparseStep, denseStep, funext_iff, update, h₁, h₂, hb, hd]
  all_goals try constructor
  all_goals intro x; split <;> simp [h₁, h₂]

theorem scan_sound (top : ℕ) (wait : ℕ → ℕ) (es : List (Edge K)) (s : Table K) (k : K)
    (h : ∀ e ∈ es, e.arrive ≤ top) :
    project (es.foldl (sparseStep top wait) s) k =
      es.foldl (fun st e => denseStep top wait st k e) (project s k) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons]
    rw [ih (sparseStep top wait s e) (fun z hz => h z (List.mem_cons_of_mem _ hz)),
        step_sound _ _ _ _ _ (h e (List.mem_cons_self ..))]

inductive Expr (K : Type*) where
  | fixed (n : ℕ)
  | choice (l r : Expr K)
  | apply (f : ℕ → ℕ) (m : Monotone f) (child : Expr K)
  | remove (trip : K) (top : ℕ) (child : Expr K)

def compile : Expr K → Profile K
  | .fixed n => Profile.const n
  | .choice l r => (compile l).meet (compile r)
  | .apply f _ t => (compile t).map f
  | .remove k top t => (compile t).ban k top

def support : Expr K → Finset K
  | .fixed _ => ∅
  | .choice l r =>
      if (compile l).base ≤ (compile r).base then support l else support r
  | .apply _ _ t => support t
  | .remove k _ t => insert k (support t)

theorem selected_witness (e : Expr K) : (compile e).keys ⊆ support e := by
  induction e with
  | fixed n => exact fun _ h => h
  | choice l r hl hr =>
    simp only [compile,support]
    have h := Profile.meet_keys (compile l) (compile r)
    split <;> rename_i h'
    · simpa [h'] using h.trans (by simpa [h'] using hl)
    · simpa [h'] using h.trans (by simpa [h'] using hr)
  | apply f mf t ih => exact (Profile.map_keys _ _).trans ih
  | remove k top t ih =>
    refine (Profile.ban_keys _ _ _).trans ?_
    intro j hj
    simp only [support, Finset.mem_insert] at hj ⊢
    exact hj.imp_right (fun h => ih h)

theorem labels_bound (e : Expr K) : (compile e).keys.card ≤ (support e).card :=
  Finset.card_le_card (selected_witness e)

theorem other_removal_unchanged (e : Expr K) (k : K) (h : k ∉ support e) :
    (compile e).eval k = (compile e).base :=
  Profile.eval_other _ _ (fun he => h (selected_witness e he))
 
theorem missed_deadline_iff (p : Profile K) (d : ℕ) (h : p.base ≤ d) :
    (∃ k, d < p.eval k) ↔ ∃ k ∈ p.keys, d < p.raw k := by
  constructor
  · rintro ⟨k, hk⟩
    have hm : k ∈ p.keys := (p.mem_iff k).2 (lt_of_le_of_lt h hk)
    exact ⟨k, hm, by simpa [Profile.eval, hm] using hk⟩
  · rintro ⟨k, hm, hk⟩
    exact ⟨k, by simpa [Profile.eval, hm] using hk⟩


end Transit
#print axioms Transit.Profile.meet_keys
#print axioms Transit.Profile.meet_equal_keys
#print axioms Transit.scan_sound

#print axioms Transit.labels_bound
#print axioms Transit.other_removal_unchanged
#print axioms Transit.missed_deadline_iff
