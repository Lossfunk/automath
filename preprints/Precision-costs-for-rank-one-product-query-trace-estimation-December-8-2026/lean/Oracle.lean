import Counting

open scoped BigOperators
open Finset
namespace NoisyProduct

abbrev Tensor (q : ℕ) := (Fin q → Bool) → ℝ

def component (x : Plane) (b : Bool) : ℝ := match b with
  | false => x.1
  | true => x.2

def productVec {q : ℕ} (v : Fin q → Plane) : Tensor q :=
  fun i => ∏ j, component (v j) (i j)

def dotT {q : ℕ} (v w : Tensor q) : ℝ :=
  ∑ i, v i * w i

def normSq {q : ℕ} (v : Tensor q) : ℝ :=
  dotT v v

theorem dot_productVec {q : ℕ} (v w : Fin q → Plane) :
    dotT (productVec v) (productVec w) = ∏ j, ip (v j) (w j) := by
  classical
  unfold dotT productVec
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j : Fin q => fun b : Bool => component (v j) b * component (w j) b)]
  apply Finset.prod_congr rfl
  intro j _
  simp [Fintype.sum_bool, ip, component, add_comm]

theorem norm_productVec {q : ℕ} (v : Fin q → Plane) (hv : ∀ j, Unit (v j)) :
    normSq (productVec v) = 1 := by
  rw [normSq, dot_productVec]
  have he (j : Fin q) : ip (v j) (v j) = 1 := hv j
  simp only [he, Finset.prod_const_one]

def spike {q : ℕ} (a : ℝ) (u : Fin q → Plane) (x : Tensor q) : Tensor q :=
  fun i => (a * dotT (productVec u) x) * productVec u i

def spikeTrace {q : ℕ} (a : ℝ) (u : Fin q → Plane) : ℝ :=
  ∑ i, a * productVec u i * productVec u i

theorem spikeTrace_eq {q : ℕ} (a : ℝ) (u : Fin q → Plane) (hu : ∀ j, Unit (u j)) :
    spikeTrace a u = a := by
  have h := norm_productVec u hu
  unfold normSq dotT at h
  unfold spikeTrace
  simp_rw [mul_assoc a]
  rw [← Finset.mul_sum, h, mul_one]

lemma spike_norm {q : ℕ} (a : ℝ) (u : Fin q → Plane) (hu : ∀ j, Unit (u j)) (x : Tensor q) :
    normSq (spike a u x) = a^2 * dotT (productVec u) x ^ 2 := by
  have h := norm_productVec u hu
  unfold normSq dotT at h
  unfold normSq dotT spike
  conv_lhs =>
    enter [2,i]
    rw [show (a * dotT (productVec u) x * productVec u i) *
        (a * dotT (productVec u) x * productVec u i) =
        (a^2 * dotT (productVec u) x ^ 2) * (productVec u i * productVec u i) by ring]
  rw [← Finset.mul_sum, h, mul_one]
  rfl

def Query (q : ℕ) := {x : Fin q → Plane // ∀ j, Unit (x j)}

noncomputable def hardFactors {q L : ℕ} (u : Fin q → Fin L) : Fin q → Plane :=
  fun j => chart (point (u j))

lemma overlap_eq {q L : ℕ} (x : Query q) (u : Fin q → Fin L) :
    dotT (productVec (hardFactors u)) (productVec x.val)^2 = overlapSq x.val u := by
  rw [dot_productVec, ← Finset.prod_pow]
  rfl

/-- Fixed, not adaptive, precision-limited reply function. -/
noncomputable def noisyOracle {q L : ℕ} (rho a : ℝ) (u : Fin q → Fin L) (x : Query q) : Tensor q := by
  classical
  exact if rho^2 < overlapSq x.val u then spike a (hardFactors u) (productVec x.val) else 0

theorem noisyOracle_valid {q L : ℕ} (rho a : ℝ) (u : Fin q → Fin L) (x : Query q) :
    normSq (noisyOracle rho a u x - spike a (hardFactors u) (productVec x.val))
      ≤ (rho*a)^2 := by
  classical
  unfold noisyOracle
  split_ifs with h
  · simp [normSq, dotT, sq_nonneg]
  · have hneg : normSq (-spike a (hardFactors u) (productVec x.val)) =
        normSq (spike a (hardFactors u) (productVec x.val)) := by simp [normSq, dotT]
    rw [zero_sub, hneg, spike_norm a (hardFactors u) (fun j => unit_chart (point (u j))), overlap_eq]
    rw [mul_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (sq_nonneg a)

inductive Procedure (q : ℕ) : ℕ → Type
  | stop {m : ℕ} : ℝ → Procedure q m
  | ask {m : ℕ} : Query q → (Tensor q → Procedure q m) → Procedure q (m+1)

def eval {q : ℕ} (o : Query q → Tensor q) {m : ℕ} : Procedure q m → ℝ
  | .stop r => r
  | .ask x f => eval o (f (o x))

noncomputable def everHit {q L : ℕ} (g : ℝ) {m : ℕ} :
    Procedure q m → Finset (Fin q → Fin L) := by
  classical
  exact fun p => match p with
    | .stop _ => ∅
    | .ask x f => cap g x.val ∪ everHit g (f 0)

theorem eval_eq_zero_if_miss {q L : ℕ} (rho a : ℝ) (u : Fin q → Fin L)
    {m : ℕ} (p : Procedure q m) (hmiss : u ∉ everHit (rho^2) p) :
    eval (noisyOracle rho a u) p = eval (fun _ => 0) p := by
  classical
  induction p with
  | stop => rfl
  | ask x f ih =>
    change u ∉ cap (rho^2) x.val ∪ everHit (rho^2) (f 0) at hmiss
    have hc : ¬ rho^2 < overlapSq x.val u := by
      intro he
      apply hmiss
      exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩)
    have h0 : noisyOracle rho a u x = 0 := by simp [noisyOracle,hc]
    rw [eval, h0]
    exact ih 0 (fun hu => hmiss (Finset.mem_union_right _ hu))

theorem everHit_count {q L D : ℕ} (g : ℝ) (hg : 0 < g) (hD : -Real.log g ≤ D)
    (hL : 0 < L) (hgrid : 16*D*L^2 ≤ q) {m : ℕ} (p : Procedure q m) :
    (everHit (L := L) g p).card ≤ m * 6^q := by
  classical
  induction p with
  | stop => simp [everHit]
  | @ask m x f ih =>
    change (cap g x.val ∪ everHit g (f 0) : Finset (Fin q → Fin L)).card ≤ (m+1)*6^q
    have he := Finset.card_union_le (cap (L := L) g x.val) (everHit g (f 0))
    have hc := cap_count g hg hD hL hgrid x.val x.property
    have hi := ih 0
    rw [Nat.add_mul,one_mul]
    exact he.trans (by omega)

#print axioms noisyOracle_valid
end NoisyProduct
