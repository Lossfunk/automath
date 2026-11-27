import Circuit
import Comparison
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

namespace MatrixSign.Supplement
noncomputable section
set_option maxHeartbeats 1000000

private lemma monoTerm {x y : ℝ} (hx : 0 ≤ x) (hx1 : x ≤ 1)
    (hy : 0 ≤ y) (hy1 : y ≤ 1) {n a : ℕ} (b : ℕ) (ha : n ≤ a) :
    x^a*y^b ≤ x^n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add, mul_assoc]
  apply mul_le_of_le_one_right (pow_nonneg hx _)
  exact mul_le_one₀ (pow_le_one₀ hx hx1) (pow_nonneg hy _) (pow_le_one₀ hy hy1)

def low6 (x : ℝ) : ℝ := 5005*x^6*(1-x)^9 + 6435*x^7*(1-x)^8 + 6435*x^8*(1-x)^7 + 5005*x^9*(1-x)^6 + 3003*x^10*(1-x)^5 + 1365*x^11*(1-x)^4 + 455*x^12*(1-x)^3 + 105*x^13*(1-x)^2 + 15*x^14*(1-x)^1 + 1*x^15*(1-x)^0
lemma low6_nonneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ low6 x := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx1
  unfold low6
  positivity
lemma low6_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : low6 x ≤ 65536*x^6 := by
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx1
  have hy1 : 1-x ≤ 1 := by linarith
  have h0 : x^6*(1-x)^9 ≤ x^6 := monoTerm hx hx1 hy hy1 9 (by decide)
  have h1 : x^7*(1-x)^8 ≤ x^6 := monoTerm hx hx1 hy hy1 8 (by decide)
  have h2 : x^8*(1-x)^7 ≤ x^6 := monoTerm hx hx1 hy hy1 7 (by decide)
  have h3 : x^9*(1-x)^6 ≤ x^6 := monoTerm hx hx1 hy hy1 6 (by decide)
  have h4 : x^10*(1-x)^5 ≤ x^6 := monoTerm hx hx1 hy hy1 5 (by decide)
  have h5 : x^11*(1-x)^4 ≤ x^6 := monoTerm hx hx1 hy hy1 4 (by decide)
  have h6 : x^12*(1-x)^3 ≤ x^6 := monoTerm hx hx1 hy hy1 3 (by decide)
  have h7 : x^13*(1-x)^2 ≤ x^6 := monoTerm hx hx1 hy hy1 2 (by decide)
  have h8 : x^14*(1-x)^1 ≤ x^6 := monoTerm hx hx1 hy hy1 1 (by decide)
  have h9 : x^15*(1-x)^0 ≤ x^6 := monoTerm hx hx1 hy hy1 0 (by decide)
  unfold low6
  nlinarith only [pow_nonneg hx 6, mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 5005 by norm_num), mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 6435 by norm_num), mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 6435 by norm_num), mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 5005 by norm_num), mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 3003 by norm_num), mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 1365 by norm_num), mul_le_mul_of_nonneg_left h6 (show (0:ℝ) ≤ 455 by norm_num), mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ 105 by norm_num), mul_le_mul_of_nonneg_left h8 (show (0:ℝ) ≤ 15 by norm_num), mul_le_mul_of_nonneg_left h9 (show (0:ℝ) ≤ 1 by norm_num)]
def high6 (x : ℝ) : ℝ := 1*x^0*(1-x)^15 + 15*x^1*(1-x)^14 + 105*x^2*(1-x)^13 + 455*x^3*(1-x)^12 + 1365*x^4*(1-x)^11 + 3003*x^5*(1-x)^10
lemma high6_nonneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ high6 x := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx1
  unfold high6
  positivity
lemma high6_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : high6 x ≤ 65536*(1-x)^10 := by
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx1
  have hy1 : 1-x ≤ 1 := by linarith
  have h0 : x^0*(1-x)^15 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 0 (by decide)
  have h1 : x^1*(1-x)^14 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 1 (by decide)
  have h2 : x^2*(1-x)^13 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 2 (by decide)
  have h3 : x^3*(1-x)^12 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 3 (by decide)
  have h4 : x^4*(1-x)^11 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 4 (by decide)
  have h5 : x^5*(1-x)^10 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 5 (by decide)
  unfold high6
  nlinarith only [pow_nonneg hy 10, mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num), mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 15 by norm_num), mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 105 by norm_num), mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 455 by norm_num), mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 1365 by norm_num), mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 3003 by norm_num)]
lemma sum6 (x : ℝ) : low6 x + high6 x = 1 := by unfold low6 high6; ring
def low7 (x : ℝ) : ℝ := 11440*x^7*(1-x)^9 + 12870*x^8*(1-x)^8 + 11440*x^9*(1-x)^7 + 8008*x^10*(1-x)^6 + 4368*x^11*(1-x)^5 + 1820*x^12*(1-x)^4 + 560*x^13*(1-x)^3 + 120*x^14*(1-x)^2 + 16*x^15*(1-x)^1 + 1*x^16*(1-x)^0
lemma low7_nonneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ low7 x := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx1
  unfold low7
  positivity
lemma low7_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : low7 x ≤ 65536*x^7 := by
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx1
  have hy1 : 1-x ≤ 1 := by linarith
  have h0 : x^7*(1-x)^9 ≤ x^7 := monoTerm hx hx1 hy hy1 9 (by decide)
  have h1 : x^8*(1-x)^8 ≤ x^7 := monoTerm hx hx1 hy hy1 8 (by decide)
  have h2 : x^9*(1-x)^7 ≤ x^7 := monoTerm hx hx1 hy hy1 7 (by decide)
  have h3 : x^10*(1-x)^6 ≤ x^7 := monoTerm hx hx1 hy hy1 6 (by decide)
  have h4 : x^11*(1-x)^5 ≤ x^7 := monoTerm hx hx1 hy hy1 5 (by decide)
  have h5 : x^12*(1-x)^4 ≤ x^7 := monoTerm hx hx1 hy hy1 4 (by decide)
  have h6 : x^13*(1-x)^3 ≤ x^7 := monoTerm hx hx1 hy hy1 3 (by decide)
  have h7 : x^14*(1-x)^2 ≤ x^7 := monoTerm hx hx1 hy hy1 2 (by decide)
  have h8 : x^15*(1-x)^1 ≤ x^7 := monoTerm hx hx1 hy hy1 1 (by decide)
  have h9 : x^16*(1-x)^0 ≤ x^7 := monoTerm hx hx1 hy hy1 0 (by decide)
  unfold low7
  nlinarith only [pow_nonneg hx 7, mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 11440 by norm_num), mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 12870 by norm_num), mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 11440 by norm_num), mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 8008 by norm_num), mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 4368 by norm_num), mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 1820 by norm_num), mul_le_mul_of_nonneg_left h6 (show (0:ℝ) ≤ 560 by norm_num), mul_le_mul_of_nonneg_left h7 (show (0:ℝ) ≤ 120 by norm_num), mul_le_mul_of_nonneg_left h8 (show (0:ℝ) ≤ 16 by norm_num), mul_le_mul_of_nonneg_left h9 (show (0:ℝ) ≤ 1 by norm_num)]
def high7 (x : ℝ) : ℝ := 1*x^0*(1-x)^16 + 16*x^1*(1-x)^15 + 120*x^2*(1-x)^14 + 560*x^3*(1-x)^13 + 1820*x^4*(1-x)^12 + 4368*x^5*(1-x)^11 + 8008*x^6*(1-x)^10
lemma high7_nonneg (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ high7 x := by
  have h : 0 ≤ 1-x := sub_nonneg.mpr hx1
  unfold high7
  positivity
lemma high7_bound (x : ℝ) (hx : 0 ≤ x) (hx1 : x ≤ 1) : high7 x ≤ 65536*(1-x)^10 := by
  have hy : 0 ≤ 1-x := sub_nonneg.mpr hx1
  have hy1 : 1-x ≤ 1 := by linarith
  have h0 : x^0*(1-x)^16 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 0 (by decide)
  have h1 : x^1*(1-x)^15 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 1 (by decide)
  have h2 : x^2*(1-x)^14 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 2 (by decide)
  have h3 : x^3*(1-x)^13 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 3 (by decide)
  have h4 : x^4*(1-x)^12 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 4 (by decide)
  have h5 : x^5*(1-x)^11 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 5 (by decide)
  have h6 : x^6*(1-x)^10 ≤ (1-x)^10 := by
    rw [mul_comm]; exact monoTerm hy hy1 hx hx1 6 (by decide)
  unfold high7
  nlinarith only [pow_nonneg hy 10, mul_le_mul_of_nonneg_left h0 (show (0:ℝ) ≤ 1 by norm_num), mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 16 by norm_num), mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ 120 by norm_num), mul_le_mul_of_nonneg_left h3 (show (0:ℝ) ≤ 560 by norm_num), mul_le_mul_of_nonneg_left h4 (show (0:ℝ) ≤ 1820 by norm_num), mul_le_mul_of_nonneg_left h5 (show (0:ℝ) ≤ 4368 by norm_num), mul_le_mul_of_nonneg_left h6 (show (0:ℝ) ≤ 8008 by norm_num)]
lemma sum7 (x : ℝ) : low7 x + high7 x = 1 := by unfold low7 high7; ring
def beta6 : ℝ := 8/15015
def beta7 : ℝ := 1/5005

lemma bernstein_Q (t x : ℝ) : -Q t x = beta6*t*low6 x + beta7*low7 x := by
  unfold Q beta6 beta7 low6 low7 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16
  ring

def F (t x : ℝ) : ℝ := -Q t x / (beta6*t+beta7)
def R (t x : ℝ) : ℝ := 1-F t (1-x)
def step (t x : ℝ) : ℝ := R t (F t x)

private lemma denominator_pos {t : ℝ} (ht : 0 < t) : 0 < beta6*t+beta7 := by
  unfold beta6 beta7
  positivity

lemma F_bounds (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 ≤ F t x ∧ F t x ≤ 65536*x^6) ∧
    (0 ≤ 1-F t x ∧ 1-F t x ≤ 65536*(1-x)^10) := by
  have hd := denominator_pos ht
  have hw₀ : 0 ≤ beta6*t := by unfold beta6; positivity
  have hw₁ : 0 ≤ beta7 := by unfold beta7; positivity
  have hQ := bernstein_Q t x
  have hp7 : x^7 ≤ x^6 := by simpa [pow_succ] using mul_le_of_le_one_right (pow_nonneg hx 6) hx1
  have h7 := (low7_bound x hx hx1).trans (mul_le_mul_of_nonneg_left hp7 (by norm_num))
  have hsum6 := sum6 x
  have hsum7 := sum7 x
  unfold F
  rw [hQ]
  have hr : 1 - (beta6*t*low6 x + beta7*low7 x)/(beta6*t+beta7) =
    (beta6*t*high6 x+beta7*high7 x)/(beta6*t+beta7) := by
    field_simp
    linear_combination -beta6*t*hsum6 - beta7*hsum7
  rw [hr]
  refine ⟨⟨div_nonneg ?_ hd.le, (div_le_iff₀ hd).2 ?_⟩,
    ⟨div_nonneg ?_ hd.le, (div_le_iff₀ hd).2 ?_⟩⟩
  · exact add_nonneg (mul_nonneg hw₀ (low6_nonneg x hx hx1)) (mul_nonneg hw₁ (low7_nonneg x hx hx1))
  · nlinarith only [mul_le_mul_of_nonneg_left (low6_bound x hx hx1) hw₀,
      mul_le_mul_of_nonneg_left h7 hw₁]
  · exact add_nonneg (mul_nonneg hw₀ (high6_nonneg x hx hx1)) (mul_nonneg hw₁ (high7_nonneg x hx hx1))
  · nlinarith only [mul_le_mul_of_nonneg_left (high6_bound x hx hx1) hw₀,
      mul_le_mul_of_nonneg_left (high7_bound x hx hx1) hw₁]

lemma step_bounds (t x : ℝ) (ht : 0 < t) (hx : 0 ≤ x) (hx1 : x ≤ 1) :
    (0 ≤ step t x ∧ step t x ≤ (65536:ℝ)^11*x^60) ∧
    (0 ≤ 1-step t x ∧ 1-step t x ≤ (65536:ℝ)^7*(1-x)^60) := by
  have hf := F_bounds t x ht hx hx1
  have hR := F_bounds t (1-F t x) ht hf.2.1 (by linarith [hf.1.1])
  rw [show 1-(1-F t x) = F t x by ring] at hR
  unfold step R
  rw [show 1-(1-F t (1-F t x)) = F t (1-F t x) by ring]
  refine ⟨⟨hR.2.1, hR.2.2.trans ?_⟩, ⟨hR.1.1, hR.1.2.trans ?_⟩⟩
  · calc
      _ ≤ 65536 * (65536*x^6)^10 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.1.1 hf.1.2 _) (by norm_num)
      _ = _ := by ring
  · calc
      _ ≤ 65536 * (65536*(1-x)^10)^6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hf.2.1 hf.2.2 _) (by norm_num)
      _ = _ := by rw [mul_pow, ← pow_mul]; ring

#print axioms step_bounds
end
end MatrixSign.Supplement
