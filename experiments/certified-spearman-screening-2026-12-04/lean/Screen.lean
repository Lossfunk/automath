import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
open scoped BigOperators
namespace Screen
noncomputable section
set_option linter.unusedSectionVars false
variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def sg (a b : ℝ) : ℝ := if b < a then 1 else if a < b then -1 else 0
def rank (x : ι → ℝ) (s : Finset ι) (i : ι) : ℝ := ∑ j ∈ s, sg (x i) (x j)
def lift (x : ι → ℝ) (s : Finset ι) (i : ι) : ℝ := if i ∈ s then rank x s i else 0
def dot (a b : ι → ℝ) : ℝ := ∑ i, a i * b i
def mag2 (a : ι → ℝ) : ℝ := ∑ i, a i ^ 2
def sub (a b : ι → ℝ) : ι → ℝ := fun i => a i - b i

theorem rank_is_doubled_centered (x : ι → ℝ) (s : Finset ι) (i : ι) :
    rank x s i = ∑ j ∈ s, (2 * (if x j < x i then 1 else 0) +
       (if x j = x i then 1 else 0) - 1) := by
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy (x j) (x i) with lt | eq | gt
  · norm_num [sg, lt, ne_of_lt lt, not_lt_of_ge lt.le]
  · simp [sg, eq]
  · norm_num [sg, gt, ne_of_gt gt, not_lt_of_ge gt.le]

theorem rank_error (x : ι → ℝ) {t s : Finset ι} (hs : t ⊆ s) (i : ι) :
    |rank x s i - rank x t i| ≤ ((s \ t).card : ℝ) := by
  have h := Finset.sum_sdiff (f := fun j => sg (x i) (x j)) hs
  have d : rank x s i - rank x t i = ∑ j ∈ s \ t, sg (x i) (x j) := by
    unfold rank
    linarith
  rw [d]
  calc
    _ ≤ ∑ j ∈ s \ t, |sg (x i) (x j)| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ _j ∈ s \ t, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      unfold sg
      split_ifs <;> norm_num
    _ = _ := by simp

theorem rank_radius (x : ι → ℝ) {t s : Finset ι} (hs : t ⊆ s) :
    mag2 (sub (lift x s) (lift x t)) ≤
      (∑ i ∈ s \ t, (rank x s i)^2) + (t.card : ℝ) * ((s \ t).card : ℝ)^2 := by
  classical
  let f := fun i => (sub (lift x s) (lift x t) i)^2
  change ∑ i, f i ≤ _
  have hz : ∑ i ∈ s, f i = ∑ i, f i := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have ht : i ∉ t := fun h => hi (hs h)
    simp [f, sub, lift, hi, ht]
  rw [← hz, ← Finset.sum_sdiff (f := f) hs]
  apply add_le_add
  · apply le_of_eq
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hi
    simp [f, sub, lift, h1, h2]
  · calc
      _ ≤ ∑ _i ∈ t, ((s \ t).card : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i hi
        simp only [f, sub, lift, if_pos hi, if_pos (hs hi)]
        rw [← sq_abs (rank x s i - rank x t i)]
        exact (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).2 (rank_error x hs i)
      _ = _ := by simp

theorem cs (a b : ι → ℝ) : (dot a b)^2 ≤ mag2 a * mag2 b :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem sub_sq (a b : ι → ℝ) :
    mag2 (sub a b) = mag2 a + mag2 b - 2 * dot a b := by
  unfold mag2 sub dot
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem dot_sub_l (a b c : ι → ℝ) :
    dot (sub a b) c = dot a c - dot b c := by
  simp [dot, sub, sub_mul, Finset.sum_sub_distrib]
theorem dot_sub_r (a b c : ι → ℝ) :
    dot a (sub b c) = dot a b - dot a c := by
  simp [dot, sub, mul_sub, Finset.sum_sub_distrib]
theorem dot_symm (a b : ι → ℝ) : dot a b = dot b a := by
  simp only [dot, mul_comm]

def unit (a : ι → ℝ) (A : ℝ) : ι → ℝ := fun i => a i / A

theorem dot_unit (a b : ι → ℝ) (A B : ℝ) :
    dot (unit a A) (unit b B) = dot a b / (A*B) := by
  simp only [dot, unit]
  simp_rw [div_mul_div_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

theorem mag2_unit (a : ι → ℝ) {A : ℝ} (hp : 0 < A) (ha : mag2 a = A^2) :
    mag2 (unit a A) = 1 := by
  calc
    _ = mag2 a / A^2 := by
      simp only [mag2, unit]
      simp_rw [div_pow]
      simp only [div_eq_mul_inv, Finset.sum_mul]
    _ = 1 := by rw [ha, div_self (pow_ne_zero _ hp.ne')]

/-- When the perturbation radius is less than the old norm, the squared
    distance on normalizing is bounded by twice the relative error squared. -/
theorem angular_cap (a u : ι → ℝ) {A U e : ℝ}
    (ap : 0 < A) (up : 0 < U) (ha : mag2 a = A^2) (hu : mag2 u = U^2)
    (hep : 0 ≤ e) (hes : e < A) (he : mag2 (sub a u) ≤ e^2) :
    mag2 (sub (unit a A) (unit u U)) ≤ 2 * (e/A)^2 := by
  let c := dot (unit a A) (unit u U)
  have cm : c*(A*U) = dot a u := by
    change dot (unit a A) (unit u U) * (A*U) = _
    rw [dot_unit]
    exact div_mul_cancel₀ _ (mul_pos ap up).ne'
  have hcs : c^2 ≤ 1 := by
    have h := cs (unit a A) (unit u U)
    rwa [mag2_unit _ ap ha, mag2_unit _ up hu, mul_one] at h
  have eA : e^2 < A^2 := by nlinarith [mul_pos (sub_pos.mpr hes) (show 0 < A+e by linarith)]
  have hp : 0 ≤ c := by
    have hh : 0 < dot a u := by
      rw [sub_sq, ha, hu] at he
      nlinarith only [he, eA, sq_nonneg U]
    exact (nonneg_of_mul_nonneg_left (by rw [cm]; exact hh.le : 0 ≤ c*(A*U)) (mul_pos ap up))
  have cp : c ≤ 1 := by nlinarith [sq_nonneg (c-1)]
  rw [sub_sq, mag2_unit _ ap ha, mag2_unit _ up hu]
  change 1 + 1 - 2*c ≤ _
  rw [div_pow, ← mul_div_assoc]
  apply (le_div_iff₀ (pow_pos ap _)).2
  rw [sub_sq, ha, hu, ← cm] at he
  have hc : 0 ≤ c-c^2 := by nlinarith only [mul_nonneg hp (sub_nonneg.mpr cp)]
  nlinarith only [he, sq_nonneg (U-A*c), mul_nonneg hc (sq_nonneg A)]

theorem cosine_screen (a b u v : ι → ℝ) {A B U V e f E F : ℝ}
    (ap : 0 < A) (bp : 0 < B) (up : 0 < U) (vp : 0 < V)
    (ha : mag2 a = A^2) (hb : mag2 b = B^2)
    (hu : mag2 u = U^2) (hv : mag2 v = V^2)
    (ep : 0 ≤ e) (fp : 0 ≤ f) (es : e < A) (fs : f < B)
    (he : mag2 (sub a u) ≤ e^2) (hf : mag2 (sub b v) ≤ f^2)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hE2 : 2*(e/A)^2 ≤ E^2) (hF2 : 2*(f/B)^2 ≤ F^2) :
    |dot (unit u U) (unit v V)| ≤ |dot (unit a A) (unit b B)| + E + F := by
  have h1 := angular_cap a u ap up ha hu ep es he
  have h2 := angular_cap b v bp vp hb hv fp fs hf
  have h3 := cs (sub (unit a A) (unit u U)) (unit b B)
  have h4 := cs (unit u U) (sub (unit b B) (unit v V))
  rw [mag2_unit _ bp hb, mul_one] at h3
  rw [mag2_unit _ up hu, one_mul] at h4
  have c1 : |dot (sub (unit a A) (unit u U)) (unit b B)| ≤ E := by
    refine (sq_le_sq₀ (abs_nonneg _) hE).mp ?_
    rw [sq_abs]
    exact h3.trans (h1.trans hE2)
  have c2 : |dot (unit u U) (sub (unit b B) (unit v V))| ≤ F := by
    refine (sq_le_sq₀ (abs_nonneg _) hF).mp ?_
    rw [sq_abs]
    exact h4.trans (h2.trans hF2)
  rw [dot_sub_l] at c1
  rw [dot_sub_r] at c2
  have k1 := abs_sub_abs_le_abs_sub (dot (unit u U) (unit b B)) (dot (unit a A) (unit b B))
  have k2 := abs_sub_abs_le_abs_sub (dot (unit u U) (unit v V)) (dot (unit u U) (unit b B))
  rw [abs_sub_comm] at k1 k2
  linarith

/-- Tested screen: a rationally bounded cosine on full zero-padded ranks,
    plus two orthogonal deletion radii, cannot hide a qualifying pair. -/
theorem certify (x y : ι → ℝ) (s t : Finset ι) {A B U V e f E F τ : ℝ}
    (ap : 0 < A) (bp : 0 < B) (up : 0 < U) (vp : 0 < V)
    (ha : mag2 (lift x s) = A^2) (hb : mag2 (lift y t) = B^2)
    (hu : mag2 (lift x (s ∩ t)) = U^2) (hv : mag2 (lift y (s ∩ t)) = V^2)
    (ep : 0 ≤ e) (fp : 0 ≤ f) (es : e < A) (fs : f < B)
    (he : (∑ i ∈ s \ (s ∩ t), (rank x s i)^2) +
      ((s ∩ t).card : ℝ) * ((s \ (s ∩ t)).card : ℝ)^2 ≤ e^2)
    (hf : (∑ i ∈ t \ (s ∩ t), (rank y t i)^2) +
      ((s ∩ t).card : ℝ) * ((t \ (s ∩ t)).card : ℝ)^2 ≤ f^2)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hE2 : 2*(e/A)^2 ≤ E^2) (hF2 : 2*(f/B)^2 ≤ F^2)
    (skip : |dot (lift x s) (lift y t)| / (A*B) + E + F < τ) :
    |dot (unit (lift x (s ∩ t)) U) (unit (lift y (s ∩ t)) V)| < τ := by
  have bnd := cosine_screen (lift x s) (lift y t) (lift x (s ∩ t)) (lift y (s ∩ t))
    ap bp up vp ha hb hu hv ep fp es fs
    ((rank_radius x Finset.inter_subset_left).trans he)
    ((rank_radius y Finset.inter_subset_right).trans hf) hE hF hE2 hF2
  rw [dot_unit (lift x s) (lift y t) A B, abs_div, abs_of_pos (mul_pos ap bp)] at bnd
  exact bnd.trans_lt skip


theorem sg_skew (a b : ℝ) : sg a b = -sg b a := by
  rcases lt_trichotomy a b with h | h | h
  · norm_num [sg, h, not_lt_of_ge h.le]
  · simp [sg, h]
  · norm_num [sg, h, not_lt_of_ge h.le]

theorem rank_sum_zero (x : ι → ℝ) (t : Finset ι) : (∑ i ∈ t, rank x t i) = 0 := by
  have hs : (∑ i ∈ t, rank x t i) = -(∑ i ∈ t, rank x t i) := by
    unfold rank
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    exact sg_skew _ _
  linarith

def projected (x : ι → ℝ) (s t : Finset ι) (μ : ℝ) (i : ι) : ℝ :=
  if i ∈ t then rank x s i - μ else 0

theorem projected_radius (x : ι → ℝ) {t s : Finset ι} (hs : t ⊆ s) {μ : ℝ}
    (hm : (∑ i ∈ t, rank x s i) = (t.card : ℝ)*μ) :
    mag2 (sub (projected x s t μ) (lift x t)) ≤ (t.card : ℝ)*((s \ t).card : ℝ)^2 := by
  let d := fun i => rank x s i - rank x t i
  have sm : ∑ i ∈ t, d i = (t.card : ℝ)*μ := by
    simp [d, Finset.sum_sub_distrib, rank_sum_zero, hm]
  have hn : 0 ≤ (t.card : ℝ)*μ^2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  have expr :
      (∑ i ∈ t, (d i - μ)^2) = (∑ i ∈ t, (d i)^2) - (t.card : ℝ)*μ^2 := by
    have hterm (i : ι) : (d i-μ)^2 = d i^2 - (2*μ)*d i + μ^2 := by ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul, sm]
    ring
  have fold : mag2 (sub (projected x s t μ) (lift x t)) = ∑ i ∈ t, (d i - μ)^2 := by
    unfold mag2
    rw [← Finset.sum_subset (Finset.subset_univ t) (by
      intro i _ h
      simp [sub, projected, lift, h])]
    apply Finset.sum_congr rfl
    intro i hi
    simp only [d, sub, projected, lift, if_pos hi]
    congr 1
    ring
  rw [fold, expr]
  have hbig : (∑ i ∈ t, (d i)^2) ≤ (t.card : ℝ)*((s \ t).card : ℝ)^2 := by
    calc
      _ ≤ ∑ _i ∈ t, ((s \ t).card : ℝ)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rw [← sq_abs (d i)]
        exact (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg _)).2 (rank_error x hs i)
      _ = _ := by simp
  linarith

theorem project_moments (t : Finset ι) (a b : ι → ℝ) (μ ν : ℝ)
    (ha : (∑ i ∈ t, a i) = (t.card : ℝ)*μ) (hb : (∑ i ∈ t, b i) = (t.card : ℝ)*ν) :
    (∑ i ∈ t, (a i-μ)*(b i-ν)) =
       (∑ i ∈ t, a i*b i) - (t.card : ℝ)*μ*ν := by
  have tf (i : ι) : (a i-μ)*(b i-ν) = a i*b i-ν*a i-μ*b i+μ*ν := by ring
  simp only [tf, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, ha, hb]
  ring

theorem positive_denominator_gate {C A B L M q r τ : ℝ}
    (a : 0 < L) (b : 0 < M) (ha : L ≤ A) (hb : M ≤ B)
    (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h : |C| + q*M + r*L < τ*(L*M)) :
    |C| / (A*B) + q/A + r/B < τ := by
  have ap := a.trans_le ha
  have bp := b.trans_le hb
  have c1 := div_le_div_of_nonneg_left (abs_nonneg C) (mul_pos a b) (mul_le_mul ha hb b.le ap.le)
  have c2 := div_le_div_of_nonneg_left hq a ha
  have c3 := div_le_div_of_nonneg_left hr b hb
  have hh : (|C| + q*M + r*L)/(L*M) < τ := (div_lt_iff₀ (mul_pos a b)).2 h
  have he : |C| / (L*M) + q/L + r/M = (|C| + q*M + r*L)/(L*M) := by
    field_simp [a.ne', b.ne']; ring
  exact lt_of_le_of_lt (add_le_add (add_le_add c1 c2) c3) (he ▸ hh)

theorem certify_projected (x y : ι → ℝ) (s t : Finset ι) (μ ν : ℝ)
    {A B U V e f E F τ : ℝ}
    (mx : (∑ i ∈ s ∩ t, rank x s i) = ((s ∩ t).card : ℝ)*μ)
    (my : (∑ i ∈ s ∩ t, rank y t i) = ((s ∩ t).card : ℝ)*ν)
    (ap : 0 < A) (bp : 0 < B) (up : 0 < U) (vp : 0 < V)
    (ha : mag2 (projected x s (s ∩ t) μ) = A^2)
    (hb : mag2 (projected y t (s ∩ t) ν) = B^2)
    (hu : mag2 (lift x (s ∩ t)) = U^2) (hv : mag2 (lift y (s ∩ t)) = V^2)
    (ep : 0 ≤ e) (fp : 0 ≤ f) (es : e < A) (fs : f < B)
    (he : ((s ∩ t).card : ℝ) * ((s \ (s ∩ t)).card : ℝ)^2 ≤ e^2)
    (hf : ((s ∩ t).card : ℝ) * ((t \ (s ∩ t)).card : ℝ)^2 ≤ f^2)
    (hE : 0 ≤ E) (hF : 0 ≤ F) (hE2 : 2*(e/A)^2 ≤ E^2) (hF2 : 2*(f/B)^2 ≤ F^2)
    (skip : |dot (unit (projected x s (s ∩ t) μ) A)
      (unit (projected y t (s ∩ t) ν) B)| + E + F < τ) :
    |dot (unit (lift x (s ∩ t)) U) (unit (lift y (s ∩ t)) V)| < τ :=
  (cosine_screen _ _ _ _ ap bp up vp ha hb hu hv ep fp es fs
    ((projected_radius x Finset.inter_subset_left mx).trans he)
    ((projected_radius y Finset.inter_subset_right my).trans hf)
    hE hF hE2 hF2).trans_lt skip

#print axioms rank_is_doubled_centered
#print axioms certify
#print axioms projected_radius
#print axioms project_moments
#print axioms certify_projected
#print axioms positive_denominator_gate
end
end Screen
