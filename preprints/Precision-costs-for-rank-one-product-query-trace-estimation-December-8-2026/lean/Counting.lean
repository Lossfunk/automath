import Geometry

open scoped BigOperators
open Finset
namespace NoisyProduct

def ndist (a b : ℕ) : ℕ := (a-b)+(b-a)

theorem ndist_sq (a b : ℕ) : ((ndist a b : ℕ):ℝ)^2 = ((a:ℝ)-(b:ℝ))^2 := by
  rcases le_total a b with h | h
  · rw [ndist, Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]
    ring
  · rw [ndist, Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

noncomputable def weight (k : ℕ) : ℝ := (1/2:ℝ)^k

theorem weight_range (n : ℕ) : ∑ k ∈ range n, weight k ≤ 2 := by
  have he := geom_sum_mul_neg (1/2:ℝ) n
  have hp : 0 ≤ (1/2:ℝ)^n := by positivity
  unfold weight
  norm_num at he
  linarith

theorem one_dimensional_mass (L : ℕ) (a : Fin L) :
    ∑ k : Fin L, weight (ndist k.val a.val) ≤ 3 := by
  rw [Fin.sum_univ_eq_sum_range (fun k => weight (ndist k a.val))]
  have hav := a.isLt
  generalize hka : a.val = k₀ at *
  let b := L - (k₀+1)
  have he : L = k₀+1+b := by dsimp [b]; omega
  conv_lhs => rw [he, Finset.sum_range_add]
  have hleft : (∑ k ∈ range (k₀+1), weight (ndist k k₀)) =
      ∑ k ∈ range (k₀+1), weight k := by
    rw [← Finset.sum_range_reflect weight (k₀+1)]
    apply Finset.sum_congr rfl
    intro k hk
    have h : k ≤ k₀ := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    simp [ndist, Nat.sub_eq_zero_of_le h]
  have hright : (∑ k ∈ range b, weight (ndist (k₀+1+k) k₀)) =
      (1/2:ℝ)*(∑ k ∈ range b, weight k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    have h1 : ndist (k₀+1+k) k₀ = k+1 := by unfold ndist; omega
    rw [h1, weight, weight, pow_succ']
  rw [hleft, hright]
  have h1 := weight_range (k₀+1)
  have h2 := weight_range b
  linarith

noncomputable def point {L : ℕ} (a : Fin L) : ℝ := (a.val:ℝ)/(L:ℝ)

lemma point_nonneg {L : ℕ} (a : Fin L) : 0 ≤ point a := by unfold point; positivity

lemma point_le_one {L : ℕ} (a : Fin L) : point a ≤ 1 := by
  have hL : (0:ℝ)<L := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  unfold point
  rw [div_le_iff₀ hL, one_mul]
  exact_mod_cast a.isLt.le

lemma index_dist_sq {L : ℕ} (a b : Fin L) :
    ((ndist a.val b.val : ℕ):ℝ)^2 = (L:ℝ)^2 * (point b-point a)^2 := by
  have hL : (0:ℝ)<L := by exact_mod_cast (Nat.zero_lt_of_lt a.isLt)
  rw [ndist_sq]
  unfold point
  field_simp
  ring

noncomputable def overlapSq {q L : ℕ} (x : Fin q → Plane) (u : Fin q → Fin L) : ℝ :=
  ∏ j, ip (chart (point (u j))) (x j) ^ 2

theorem budget_implies_close {q L D : ℕ} (g : ℝ) (hg : 0 < g) (hD : -Real.log g ≤ D)
    (hL : 0 < L) (hgrid : 16 * D * L^2 ≤ q)
    (x : Fin q → Plane) (hx : ∀ j, Unit (x j)) :
    ∃ a : Fin q → Fin L, ∀ u : Fin q → Fin L, g ≤ overlapSq x u →
      ∑ j, ndist (u j).val (a j).val ≤ q := by
  classical
  have hxbest (j : Fin q) : ∃ c : Fin L, ∀ i : Fin L,
      defect (x j) (point c) ≤ defect (x j) (point i) := by
    have hn : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0,hL⟩, Finset.mem_univ _⟩
    obtain ⟨c, _, hh⟩ := Finset.exists_min_image Finset.univ
      (fun k : Fin L => defect (x j) (point k)) hn
    exact ⟨c, fun i => hh i (Finset.mem_univ _)⟩
  choose a ha using hxbest
  refine ⟨a, ?_⟩
  intro u hu
  let d : Fin q → ℝ := fun j => defect (x j) (point (u j))
  have hd1 (j : Fin q) : d j ≤ 1 := defect_le_one _ (hx j) _
  have hprod : g ≤ ∏ j, (1-d j) := by
    unfold overlapSq at hu
    have he (j : Fin q) : 1-d j = ip (chart (point (u j))) (x j)^2 := by
      have he := ip_wedge (chart (point (u j))) (x j) (unit_chart _) (hx j)
      unfold d defect
      linarith
    simpa only [he] using hu
  have hdtotal' : ∑ j, d j ≤ (D:ℝ) := (mass_controls_defect d hd1 g hg hprod).trans hD
  let f : Fin q → ℝ := fun j => (ndist (u j).val (a j).val : ℝ)
  have hfsq (j : Fin q) : f j ^2 ≤ (16*(L:ℝ)^2)*d j := by
    have hc := closest_controls_distance (x j) (hx j) (point (u j)) (point (a j))
      (point_nonneg _) (point_le_one _) (point_nonneg _) (point_le_one _) (ha j (u j))
    change ((ndist (u j).val (a j).val : ℕ):ℝ)^2 ≤ _
    rw [index_dist_sq]
    calc
      _ ≤ (L:ℝ)^2*(16*d j) := mul_le_mul_of_nonneg_left hc (by positivity)
      _ = _ := by ring
  have hq : 16*(D:ℝ)*(L:ℝ)^2≤q := by exact_mod_cast hgrid
  have hf : ∑ j, f j ^2 ≤ q := by
    calc
      _ ≤ ∑ j, (16*(L:ℝ)^2)*d j := Finset.sum_le_sum fun j _ => hfsq j
      _ = (16*(L:ℝ)^2)*(∑ j,d j) := (Finset.mul_sum ..).symm
      _ ≤ (16*(L:ℝ)^2)*(D:ℝ) := mul_le_mul_of_nonneg_left hdtotal' (by positivity)
      _ = 16*(D:ℝ)*(L:ℝ)^2 := by ring
      _ ≤ q := hq
  have hcs : (∑ j, f j)^2 ≤ (q:ℝ)*(∑ j, f j ^2) := by
    simpa using (sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin q))) (f := f))
  have hq0 : (0:ℝ)≤q := by positivity
  have h2 := hcs.trans (mul_le_mul_of_nonneg_left hf hq0)
  have htotal : ∑ j, f j ≤ (q:ℝ) := by
    have hf0 : 0≤∑ j,f j := Finset.sum_nonneg fun _ _ => by unfold f; positivity
    nlinarith
  unfold f at htotal
  exact_mod_cast htotal

noncomputable def cap {q L : ℕ} (g : ℝ) (x : Fin q → Plane) : Finset (Fin q → Fin L) := by
  classical
  exact Finset.univ.filter (fun u => g < overlapSq x u)

theorem cap_count {q L D : ℕ} (g : ℝ) (hg : 0 < g) (hD : -Real.log g ≤ D)
    (hL : 0 < L) (hgrid : 16 * D * L^2 ≤ q)
    (x : Fin q → Plane) (hx : ∀ j, Unit (x j)) : (cap (L := L) g x).card ≤ 6^q := by
  classical
  obtain ⟨a, ha⟩ := budget_implies_close g hg hD hL hgrid x hx
  let w : (Fin q → Fin L) → ℝ := fun u => ∏ j, weight (ndist (u j).val (a j).val)
  have hlow (u : Fin q → Fin L) (hu : u ∈ cap g x) : weight q ≤ w u := by
    have hhit : g < overlapSq x u := (Finset.mem_filter.mp hu).2
    have hsum := ha u hhit.le
    unfold w weight
    rw [Finset.prod_pow_eq_pow_sum]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hsum
  have hall : (∑ u : Fin q → Fin L, w u) ≤ 3^q := by
    unfold w
    rw [← Fintype.prod_sum (fun j : Fin q => fun u : Fin L => weight (ndist u.val (a j).val))]
    · calc
        _ ≤ ∏ _i : Fin q, (3:ℝ) := Finset.prod_le_prod
          (fun i _ => Finset.sum_nonneg fun _ _ => by unfold weight; positivity)
          (fun i _ => one_dimensional_mass L (a i))
        _ = _ := by simp
  have hcard : ((cap (L := L) g x).card:ℝ)*weight q ≤ 3^q := by
    calc
      _ = ∑ _u ∈ cap (L := L) g x, weight q := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ cap (L := L) g x, w u := Finset.sum_le_sum hlow
      _ ≤ ∑ u : Fin q → Fin L, w u := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun i _ _ => Finset.prod_nonneg
          (fun _ _ => by unfold weight; positivity))
      _ ≤ _ := hall
  have hw : weight q * (2:ℝ)^q = 1 := by unfold weight; rw [← mul_pow]; norm_num
  have he := mul_le_mul_of_nonneg_right hcard (show (0:ℝ)≤2^q by positivity)
  rw [mul_assoc, hw, mul_one, ← mul_pow] at he
  norm_num at he
  exact_mod_cast he

#print axioms cap_count
end NoisyProduct
