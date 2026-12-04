import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

noncomputable section

namespace ReleaseAudit

inductive Tree where
  | finish (value : ℝ)
  | node (value p : ℝ) (fail pass : Tree)

def value : Tree → ℝ
  | .finish v => v
  | .node v _ _ _ => v

def lawful : Tree → Prop
  | .finish v => 0 ≤ v
  | .node v p lf rt =>
      0 ≤ v ∧ 0 ≤ p ∧ p ≤ 1 ∧ unlawful_helper v p lf rt ∧ lawful lf ∧ lawful rt
where
  unlawful_helper v p lf rt := (1-p)*value lf + p*value rt ≤ v

def hit (cut : ℝ) : Tree → ℝ
  | .finish v => if cut ≤ v then 1 else 0
  | .node v p lf rt => if cut ≤ v then 1 else (1-p)*hit cut lf + p*hit cut rt

theorem finite_anytime (cut : ℝ) (tree : Tree) (h : lawful tree) :
    cut * hit cut tree ≤ value tree := by
  induction tree with
  | finish v =>
    simp only [lawful] at h
    by_cases hv : cut ≤ v <;> simp [hit,value,hv,h]
  | node v p lf rt ihl ihr =>
    rcases h with ⟨hv,hp,hq,hm,hl,hr⟩
    by_cases hh : cut ≤ v
    · simp [hit,value,hh]
    · simp only [hit,if_neg hh,value]
      have a := mul_le_mul_of_nonneg_left (ihl hl) (sub_nonneg.mpr hq)
      have b := mul_le_mul_of_nonneg_left (ihr hr) hp
      change (1-p)*value lf + p*value rt ≤ v at hm
      nlinarith

theorem false_release_risk (alpha : ℝ) (tree : Tree) (h : lawful tree)
    (ha : 0 < alpha) (h0 : value tree ≤ 1) :
    hit (1/alpha) tree ≤ alpha := by
  have hx := le_trans (finite_anytime (1/alpha) tree h) h0
  rw [mul_comm, ← mul_div_assoc, mul_one] at hx
  simpa using (div_le_iff₀ ha).mp hx

def branchCapital (e model actual : ℝ) : ℝ :=
  if actual = 0 then 0 else e * (model / actual)

theorem branch_valid (cap p q : ℝ) (hc : 0 ≤ cap)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (1-p) * branchCapital cap (1-q) (1-p) +
      p * branchCapital cap q p ≤ cap := by
  by_cases h0 : p = 0
  · subst p
    simp [branchCapital]
    nlinarith [mul_nonneg hc hq0]
  by_cases h1 : p = 1
  · subst p
    simp [branchCapital]
    nlinarith [mul_nonneg hc (sub_nonneg.mpr hq1)]
  have hz : 1-p ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  simp only [branchCapital,if_neg hz,if_neg h0]
  field_simp [h0,hz]
  ring_nf
  exact le_rfl

-- If evidence is the numerator of a likelihood ratio, a verified upper
-- envelope on every null likelihood suffices for safe rejection.
theorem envelope_reject (num bound actual alpha : ℝ)
    (ha : 0 < actual) (hab : actual ≤ bound)
    (hd : 0 < alpha) (he : bound < alpha*num) :
    (1/alpha) < num/actual := by
  rw [div_lt_div_iff₀ hd ha]
  nlinarith

def countWeight (N s f k : Nat) : Nat := k.choose s * (N-k).choose f

theorem countWeight_ratio (N s f k : Nat) (h : k < N) :
    countWeight N s f (k+1) * ((k+1-s)*(N-k)) =
      countWeight N s f k * ((k+1)*(N-k-f)) := by
  have h1 := Nat.choose_mul_succ_eq k s
  have h2 := Nat.choose_mul_succ_eq (N-(k+1)) f
  have h3 : N-(k+1)+1 = N-k := by omega
  rw [h3] at h2
  unfold countWeight
  calc
    _ = ((k+1).choose s * (k+1-s)) * ((N-(k+1)).choose f * (N-k)) := by ring
    _ = (k.choose s * (k+1)) * ((N-k).choose f * (N-k-f)) := by rw [← h1, h2]
    _ = _ := by ring

#print axioms countWeight_ratio
def upward (s f k N : ℝ) : ℝ :=
  ((k+1) / (k+1-s)) * ((N-k-f) / (N-k))

theorem ratio_decreases (s f k l N : ℝ)
    (hs : 0 ≤ s) (hf : 0 ≤ f) (hk : s ≤ k) (hkl : k ≤ l) (hl : l + f < N) :
    upward s f l N ≤ upward s f k N := by
  have hkd : 0 < k+1-s := by linarith
  have hld : 0 < l+1-s := by linarith
  have hkn : 0 < N-k := by linarith
  have hln : 0 < N-l := by linarith
  have hx : (l+1)/(l+1-s) ≤ (k+1)/(k+1-s) := by
    apply (div_le_div_iff₀ hld hkd).2
    nlinarith [mul_nonneg hs (sub_nonneg.mpr hkl)]
  have hy : (N-l-f)/(N-l) ≤ (N-k-f)/(N-k) := by
    apply (div_le_div_iff₀ hln hkn).2
    nlinarith [mul_nonneg hf (sub_nonneg.mpr hkl)]
  have hy0 : 0 ≤ (N-l-f)/(N-l) := div_nonneg (by linarith) hln.le
  have hx0 : 0 ≤ (k+1)/(k+1-s) := div_nonneg (by linarith) hkd.le
  exact mul_le_mul hx hy hy0 hx0

theorem prod_upper (l : List ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hl : ∀ x ∈ l, 0 ≤ x ∧ x ≤ a) : 0 ≤ l.prod ∧ l.prod ≤ a^l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x (by simp)
    have ht := ih (fun y hy => hl y (by simp [hy]))
    refine ⟨?_,?_⟩
    · simpa using mul_nonneg hx.1 ht.1
    · simp only [List.prod_cons,List.length_cons,pow_succ]
      rw [mul_comm (a^xs.length) a]
      exact mul_le_mul hx.2 ht.2 ht.1 ha

theorem prod_lower (l : List ℝ) (a : ℝ) (ha : 0 ≤ a)
    (hl : ∀ x ∈ l, a ≤ x) : a^l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hl x (by simp)
    have ht := ih (fun y hy => hl y (by simp [hy]))
    simp only [List.prod_cons,List.length_cons,pow_succ]
    rw [mul_comm (a^xs.length) a]
    exact mul_le_mul hx ht (pow_nonneg ha _) (le_trans ha hx)

theorem greedy_exchange (added removed : List ℝ) (lambda : ℝ)
    (hlambda : 1 ≤ lambda) (hnum : added.length ≤ removed.length)
    (ha : ∀ x ∈ added, 0 ≤ x ∧ x ≤ lambda)
    (hr : ∀ x ∈ removed, lambda ≤ x) :
    added.prod ≤ removed.prod := by
  have h0 : 0 ≤ lambda := by linarith
  have h := (prod_upper added lambda h0 ha).2
  exact le_trans h (le_trans (pow_le_pow_right₀ hlambda hnum) (prod_lower removed lambda h0 hr))

-- For a favorable alternative K ≥ T, the one-step multiplicative
-- increment of its simple likelihood ratio is at least one in successes.
theorem one_sided_ratio (K T N s f : ℝ) (h : T ≤ K)
    (hs : s ≤ T) (hf : f ≤ N-K+1)
    (hd : 0 ≤ K-s) :
    (T-s)*(N-K-f+1) ≤ (K-s)*(N-T-f+1) := by
  have a := mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hf)
  have b := mul_nonneg hd (sub_nonneg.mpr h)
  nlinarith

-- Increasing the population labels along the same draw order increases
-- every cumulative success count. This transfers a boundary-null test
-- with monotone rejection regions to all populations below that null.
theorem monotone_prefix_count (a b : List Nat) (n : Nat)
    (h : List.Forall₂ (· ≤ ·) a b) : (a.take n).sum ≤ (b.take n).sum := by
  induction h generalizing n with
  | nil => simp
  | @cons a b as bs h1 ht ih =>
    cases n with
    | zero => simp
    | succ n =>
      simp only [List.take_succ_cons,List.sum_cons]
      exact Nat.add_le_add h1 (ih n)

#print axioms monotone_prefix_count
#print axioms one_sided_ratio
inductive GateState
  | approve | reject | pending
  deriving DecidableEq

def fullGate (n successes needPass needFail : Nat) : GateState :=
  if needPass ≤ successes then .approve
  else if needFail ≤ n-successes then .reject else .pending

-- Partial evaluation never changes a staged decision. When neither side
-- is possible, even the deferred decisions need not be evaluated.
theorem partial_approve (n successes yes needPass needFail : Nat)
    (hyes : yes ≤ successes) (hh : needPass ≤ yes) :
    fullGate n successes needPass needFail = .approve := by
  simp [fullGate, le_trans hh hyes]

theorem partial_reject (n successes no needPass needFail : Nat)
    (hn : successes ≤ n) (hno : no ≤ n-successes)
    (hp : n-no < needPass) (hh : needFail ≤ no) :
    fullGate n successes needPass needFail = .reject := by
  have h0 : ¬needPass ≤ successes := by omega
  simp [fullGate,h0,le_trans hh hno]

theorem partial_pending (n successes yes no needPass needFail : Nat)
    (hn : successes ≤ n) (hyes : yes ≤ successes) (hno : no ≤ n-successes)
    (hp : n-no < needPass) (hf : n-yes < needFail) :
    fullGate n successes needPass needFail = .pending := by
  have h0 : ¬needPass ≤ successes := by omega
  have h1 : ¬needFail ≤ n-successes := by omega
  simp [fullGate,h0,h1]

-- Cached high baseline scores make some positive-gain labels impossible.
theorem ceiling_for_gain (budget base better gap : Nat)
    (h : better ≤ budget) (hc : budget ≤ base+gap) :
    ¬ base+gap < better := by omega

#print axioms ceiling_for_gain
#print axioms partial_approve
#print axioms partial_reject
#print axioms partial_pending
#print axioms greedy_exchange
#print axioms finite_anytime
#print axioms false_release_risk
#print axioms branch_valid
#print axioms envelope_reject
#print axioms ratio_decreases
end ReleaseAudit

