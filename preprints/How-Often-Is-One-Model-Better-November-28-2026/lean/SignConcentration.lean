import HardComparison
import PairingPilot

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T : Type*} [Fintype T] [DecidableEq T]

def bern (a : ℝ) (s : Bool) : ℝ := if s then a else 1-a
def productBern (a : ℝ) (σ : T → Bool) : ℝ := ∏ i, bern a (σ i)

theorem weightOf_empty (law : Bool → OutcomeLaw T) (a : ℝ) (σ : T → Bool) :
    weightOf law a [] σ = productBern a σ := by
  simp [weightOf,localWeight,localLike,productBern,bern]

theorem bern_total (a : ℝ) : ∑ s, bern a s = 1 := by simp [bern,Fintype.sum_bool]

theorem productBern_total (a : ℝ) : (∑ σ : T → Bool, productBern a σ) = 1 := by
  rw [show (∑ σ : T → Bool, productBern a σ) = ∏ _i : T, ∑ s, bern a s from
    (Fintype.prod_sum (fun _ : T => bern a)).symm]
  simp only [bern_total,Finset.prod_const_one]

omit [DecidableEq T] in
theorem productBern_nonneg (a : ℝ) (ha : 0 ≤ a) (h1 : a ≤ 1) (σ : T → Bool) :
    0 ≤ productBern a σ := by
  apply Finset.prod_nonneg
  intro i _
  cases hi : σ i <;> simp [bern,hi,ha,sub_nonneg.mpr h1]

theorem productBern_factor (a : ℝ) (f : T → Bool → ℝ) :
    (∑ σ : T → Bool, productBern a σ * ∏ i, f i (σ i)) =
      ∏ i, ∑ s, bern a s*f i s := by
  simp only [productBern,← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i s => bern a s*f i s)).symm

def centered (a : ℝ) (s : Bool) := bit s - a

theorem centered_zero (a : ℝ) : ∑ s, bern a s*centered a s = 0 := by
  simp only [bern,centered,bit,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
  ring

theorem centered_sq (a : ℝ) : ∑ s, bern a s*(centered a s)^2 = a*(1-a) := by
  simp only [bern,centered,bit,Fintype.sum_bool,Bool.false_eq_true,if_false,if_true]
  ring

theorem productBern_pair_centered (a : ℝ) (i j : T) :
    (∑ σ : T → Bool, productBern a σ * (centered a (σ i)*centered a (σ j))) =
      if i=j then a*(1-a) else 0 := by
  classical
  by_cases h : i=j
  · subst j
    let f (v : T) (s : Bool) : ℝ := if v=i then (centered a s)^2 else 1
    have hf (σ : T → Bool) : (∏ v, f v (σ v)) = centered a (σ i)*centered a (σ i) := by
      simp [f,pow_two]
    simp_rw [← hf,productBern_factor]
    have he (v : T) : (∑ s, bern a s*f v s) = if v=i then a*(1-a) else 1 := by
      by_cases hv : v=i
      · simpa [f,hv] using centered_sq a
      · simp only [f,hv,if_false,mul_one,bern_total]
    simp only [he,Finset.prod_ite_eq',Finset.mem_univ,if_true]
  · let f (v : T) (s : Bool) := (if v=i then centered a s else 1) * (if v=j then centered a s else 1)
    have hf (σ : T → Bool) : (∏ v, f v (σ v)) = centered a (σ i)*centered a (σ j) := by
      simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,if_true]
    simp_rw [← hf,productBern_factor]
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [f,h] using centered_zero a

def signFraction (σ : T → Bool) : ℝ := (∑ i, bit (σ i))/(Fintype.card T:ℝ)

theorem signFraction_cheb (a ε : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (he : 0 < ε)
    (hm : 0 < Fintype.card T) :
    (∑ σ : T → Bool, productBern a σ * ind (fun σ => ε ≤ |signFraction σ-a|) σ) ≤
      1/(4*(Fintype.card T:ℝ)*ε^2) := by
  classical
  let m : ℝ := Fintype.card T
  have hmR : 0 < m := Nat.cast_pos.mpr hm
  let Z (σ : T → Bool) := ∑ i, centered a (σ i)
  have hZ (σ : T → Bool) : signFraction σ-a = Z σ/m := by
    simp only [signFraction,Z,m,centered,Finset.sum_sub_distrib,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul]
    field_simp [hmR.ne']
  have hvar : ∑ σ : T → Bool, productBern a σ*(Z σ)^2 = m*(a*(1-a)) := by
    calc
      _ = ∑ i, ∑ j, ∑ σ : T → Bool, productBern a σ*(centered a (σ i)*centered a (σ j)) := by
        dsimp only [Z]
        simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
        rw [Finset.sum_comm (s := (Finset.univ : Finset (T → Bool)))]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        apply Finset.sum_congr rfl
        intro σ _
        ring
      _ = _ := by simp [productBern_pair_centered,m]
  have hDom (σ : T → Bool) :
      ind (fun σ => ε ≤ |signFraction σ-a|) σ ≤ (Z σ)^2/(m*ε)^2 := by
    by_cases h : ε ≤ |signFraction σ-a|
    · simp only [ind,h,if_true]
      rw [hZ,abs_div,abs_of_pos hmR,le_div_iff₀ hmR] at h
      apply (one_le_div (by positivity)).mpr
      apply sq_le_sq.mpr
      rwa [abs_of_nonneg (by positivity : 0 ≤ m*ε),mul_comm]
    · simpa [ind,h] using (show (0:ℝ) ≤ (Z σ)^2/(m*ε)^2 by positivity)
  calc
    _ ≤ ∑ σ : T → Bool, productBern a σ*((Z σ)^2/(m*ε)^2) :=
      Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hDom σ) (productBern_nonneg _ ha ha1 _)
    _ = m*(a*(1-a))/(m*ε)^2 := by
      simp_rw [div_eq_mul_inv,← mul_assoc,← Finset.sum_mul,hvar]
      ring
    _ ≤ _ := by
      have hb : a*(1-a) ≤ 1/4 := by nlinarith [sq_nonneg (a-1/2)]
      apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hb hmR.le) (by positivity)).trans_eq
      field_simp [hmR.ne',he.ne']
      <;> ring

end PairedDiscordance
#print axioms PairedDiscordance.signFraction_cheb
