import SineArithmetic
import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
import Mathlib.Algebra.ContinuedFractions.Computation.Approximations

open GenContFract
open GenContFract (of)
open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

/- Continued fraction supporting lemmas from the previously verified
HarmonicSine.lean, used here with their original namespace. -/
namespace HarmonicSine
theorem contsAux_int (x : ℝ) (n : ℕ) :
    ∃ c : Pair ℤ, (of x).contsAux n = c.map (↑) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with (_ | _ | n)
    · exact ⟨⟨1,0⟩, by simp [contsAux, Pair.map]⟩
    · exact ⟨⟨⌊x⌋,1⟩, by simp [contsAux, Pair.map]⟩
    · obtain ⟨b, hb⟩ := ih (n+1) (by omega)
      cases hs : (of x).s.get? n with
      | none =>
        exact ⟨b, (contsAux_stable_of_terminated (Nat.le_succ _) hs).trans hb⟩
      | some gp =>
        obtain ⟨a, ha⟩ := ih n (by omega)
        obtain ⟨hgp, z, hz⟩ := of_partNum_eq_one_and_exists_int_partDen_eq hs
        refine ⟨⟨z*b.a+a.a,z*b.b+a.b⟩, ?_⟩
        rw [contsAux_recurrence hs ha hb, hgp, hz]
        cases a
        cases b
        simp [nextConts, nextNum, nextDen, Pair.map]

theorem conts_int (x : ℝ) (n : ℕ) :
    ∃ p q : ℤ, (of x).nums n = p ∧ (of x).dens n = q := by
  obtain ⟨⟨p,q⟩, h⟩ := contsAux_int x (n+1)
  exact ⟨p, q, by simp [num_eq_conts_a, nth_cont_eq_succ_nth_contAux, h, Pair.map],
    by simp [den_eq_conts_b, nth_cont_eq_succ_nth_contAux, h, Pair.map]⟩

theorem of_not_terminated (x : ℝ) (hx : Irrational x) (n : ℕ) : ¬ (of x).TerminatedAt n := by
  intro h
  obtain ⟨r, hr⟩ := (terminates_iff_rat x).mp ⟨n,h⟩
  exact hx ⟨r, hr.symm⟩

theorem of_den_one_le (x : ℝ) (hx : Irrational x) (n : ℕ) : 1 ≤ (of x).dens n := by
  have hf : (1:ℝ) ≤ ((n+1).fib : ℝ) := by exact_mod_cast Nat.fib_pos.mpr (Nat.succ_pos n)
  exact hf.trans (succ_nth_fib_le_of_nth_den (Or.inr (of_not_terminated x hx (n-1))))

theorem real_abs_neg_one_natPow (n : ℕ) : |(-1:ℝ)^n| = 1 := by
  rw [← pow_abs]
  simp

theorem abs_consecutive_determinant (x : ℝ) (hx : Irrational x) (n : ℕ) :
    |(of x).nums n * (of x).dens (n+1) - (of x).dens n * (of x).nums (n+1)| = 1 := by
  have h := (SimpContFract.of x).determinant (of_not_terminated x hx n)
  change (of x).nums n * (of x).dens (n+1) - (of x).dens n * (of x).nums (n+1) = _ at h
  rw [h, real_abs_neg_one_natPow]

theorem conts_eq_reduced_convergent (x : ℝ) (hx : Irrational x) (n : ℕ) :
    (of x).nums n = ((x.convergent n).num : ℝ) ∧ (of x).dens n = ((x.convergent n).den : ℝ) := by
  obtain ⟨p,q,hp,hq⟩ := conts_int x n
  obtain ⟨p',q',hp',hq'⟩ := conts_int x (n+1)
  have hq0 : (0:ℤ) < q := by
    have h := of_den_one_le x hx n
    rw [hq] at h
    exact_mod_cast (show (0:ℝ) < (q:ℝ) by linarith)
  let r := x.convergent n
  have hr : r = Rat.divInt p q := by
    apply Rat.cast_injective (α := ℝ)
    rw [← Real.convs_eq_convergent, conv_eq_num_div_den, hp, hq,
      Rat.cast_divInt_of_ne_zero _ (Int.cast_ne_zero.mpr hq0.ne')]
  obtain ⟨c,hpc,hqc⟩ := Rat.num_den_mk hq0.ne' hr
  have hc : 0 < c := by
    have h := hq0
    rw [hqc] at h
    exact pos_of_mul_pos_left h (by positivity)
  have hdet := abs_consecutive_determinant x hx n
  rw [hp,hq,hp',hq'] at hdet
  have hi : |p*q'-q*p'| = (1:ℤ) := by exact_mod_cast hdet
  rw [hpc,hqc,show c*r.num*q'-c*(r.den:ℤ)*p' =
    c*(r.num*q'-(r.den:ℤ)*p') by ring,abs_mul,abs_of_pos hc] at hi
  have hc1 : c = 1 := Int.eq_one_of_mul_eq_one_right hc.le hi
  simp [hp,hq,hpc,hqc,hc1,r]

#print axioms conts_eq_reduced_convergent

theorem cf_den_growth (x : ℝ) (hx : Irrational x) (j : ℕ) :
    (of x).dens j + (of x).dens (j+1) ≤ (of x).dens (j+2) := by
  obtain ⟨gp, hg⟩ := Option.ne_none_iff_exists'.1 (of_not_terminated x hx (j+1))
  have ha := (of_partNum_eq_one_and_exists_int_partDen_eq hg).1
  have hb := of_one_le_get?_partDen (partDen_eq_s_b hg)
  rw [dens_recurrence hg rfl rfl, ha, one_mul]
  have h := mul_le_mul_of_nonneg_right hb (zero_le_one.trans (of_den_one_le x hx (j+1)))
  linarith

noncomputable def cfError (x : ℝ) (j : ℕ) : ℝ :=
  |(of x).dens j * x - (of x).nums j|

theorem cf_error_upper (x : ℝ) (hx : Irrational x) (j : ℕ) :
    cfError x j ≤ 1 / (of x).dens (j+1) := by
  have hq : 0 < (of x).dens j := zero_lt_one.trans_le (of_den_one_le x hx j)
  have eq : cfError x j = (of x).dens j * |x-(of x).convs j| := by
    unfold cfError
    rw [conv_eq_num_div_den]
    calc
      _ = |(of x).dens j * (x - (of x).nums j / (of x).dens j)| := by
        congr 1
        field_simp [hq.ne']; ring
      _ = _ := by rw [abs_mul, abs_of_pos hq]
  rw [eq]
  calc
    _ ≤ (of x).dens j * (1 / ((of x).dens j * (of x).dens (j+1))) :=
      mul_le_mul_of_nonneg_left (abs_sub_convs_le (of_not_terminated x hx j)) hq.le
    _ = _ := by
      have hq' : 0 < (of x).dens (j+1) := zero_lt_one.trans_le (of_den_one_le x hx (j+1))
      field_simp [hq.ne', hq'.ne']

theorem cf_error_lower (x : ℝ) (hx : Irrational x) (j : ℕ) :
    1 / (2 * (of x).dens (j+1)) ≤ cfError x j := by
  let q (j : ℕ) := (of x).dens j
  let p (j : ℕ) := (of x).nums j
  have hq (j : ℕ) : 0 < q j := zero_lt_one.trans_le (of_den_one_le x hx j)
  have heq : p j * q (j+1) - q j * p (j+1) =
      q j * (q (j+1)*x-p (j+1)) - q (j+1) * (q j*x-p j) := by ring
  have hdet := abs_consecutive_determinant x hx j
  change |p j*q (j+1)-q j*p (j+1)| = 1 at hdet
  rw [heq] at hdet
  have ht := abs_sub_le (q j*(q (j+1)*x-p (j+1))) 0 (q (j+1)*(q j*x-p j))
  rw [sub_zero, zero_sub, abs_neg] at ht
  rw [hdet, abs_mul, abs_mul, abs_of_pos (hq j), abs_of_pos (hq (j+1))] at ht
  change 1 ≤ q j*cfError x (j+1)+q (j+1)*cfError x j at ht
  have hb := mul_le_mul_of_nonneg_left (cf_error_upper x hx (j+1)) (hq j).le
  change q j*cfError x (j+1) ≤ q j*(1/q (j+2)) at hb
  have hc : q j*(1/q (j+2)) ≤ 1/2 := by
    rw [mul_one_div, div_le_iff₀ (hq (j+2))]
    have hd : q j + q (j+1) ≤ q (j+2) := cf_den_growth x hx j
    have hm : q j ≤ q (j+1) := of_den_mono
    linarith
  change 1/(2*q (j+1)) ≤ cfError x j
  apply (div_le_iff₀ (mul_pos (by norm_num) (hq (j+1)))).2
  linarith [hb.trans hc]

#print axioms cf_den_growth
#print axioms cf_error_upper
#print axioms cf_error_lower
end HarmonicSine

namespace FlintHills
open HarmonicSine

theorem real_cf_error_as_distance (x : ℝ) (hx : Irrational x) (j : ℕ) :
    cfError x j = (of x).dens j * |x - (x.convergent j : ℝ)| := by
  have hq : 0 < (of x).dens j := zero_lt_one.trans_le (of_den_one_le x hx j)
  unfold cfError
  rw [← Real.convs_eq_convergent,conv_eq_num_div_den]
  have h : (of x).dens j*x-(of x).nums j =
      (of x).dens j*(x-(of x).nums j/(of x).dens j) := by
    field_simp [hq.ne']; ring
  rw [h,abs_mul,abs_of_pos hq]

theorem cf_error_sharp_lower (x : ℝ) (hx : Irrational x) (j : ℕ) :
    1 - 2 * (of x).dens j * cfError x j ≤ (of x).dens (j+1) * cfError x j := by
  let q (j : ℕ) := (of x).dens j
  let p (j : ℕ) := (of x).nums j
  have hq (j : ℕ) : 0 < q j := zero_lt_one.trans_le (of_den_one_le x hx j)
  have heq : p j * q (j+1) - q j * p (j+1) =
      q j * (q (j+1)*x-p (j+1)) - q (j+1) * (q j*x-p j) := by ring
  have hdet := abs_consecutive_determinant x hx j
  change |p j*q (j+1)-q j*p (j+1)| = 1 at hdet
  rw [heq] at hdet
  have ht := abs_sub_le (q j*(q (j+1)*x-p (j+1))) 0 (q (j+1)*(q j*x-p j))
  rw [sub_zero, zero_sub, abs_neg] at ht
  rw [hdet, abs_mul, abs_mul, abs_of_pos (hq j), abs_of_pos (hq (j+1))] at ht
  change 1 ≤ q j*cfError x (j+1)+q (j+1)*cfError x j at ht
  have hb := cf_error_upper x hx (j+1)
  have hc : (1:ℝ)/q (j+2) ≤ 1/q (j+1) := one_div_le_one_div_of_le (hq (j+1)) of_den_mono
  have hl := cf_error_lower x hx j
  have he : 1 / q (j+1) = 2 * (1 / (2 * q (j+1))) := by
    field_simp [(hq _).ne']
  have h : cfError x (j+1) ≤ 2 * cfError x j := by
    apply hb.trans (hc.trans _)
    rw [he]
    exact mul_le_mul_of_nonneg_left hl (by norm_num)
  have h' := mul_le_mul_of_nonneg_left h (hq j).le
  change 1 - 2 * q j * cfError x j ≤ q (j+1) * cfError x j
  linarith

theorem cf_convergent_injective (x : ℝ) (hx : Irrational x) :
    Function.Injective x.convergent := by
  refine injective_of_lt_imp_ne ?_
  intro n m hnm he
  by_cases hh : m = n+1
  · subst m
    have hdet := abs_consecutive_determinant x hx n
    obtain ⟨hn,hd⟩ := conts_eq_reduced_convergent x hx n
    obtain ⟨hm,hmd⟩ := conts_eq_reduced_convergent x hx (n+1)
    rw [hn,hd,hm,hmd,he,mul_comm ((x.convergent (n+1)).num:ℝ),sub_self,abs_zero] at hdet
    norm_num at hdet
  · have hlt : n+2 ≤ m := by omega
    have hg : (of x).dens n < (of x).dens (n+2) := by
      linarith [cf_den_growth x hx n, of_den_one_le x hx (n+1)]
    have hm : (of x).dens (n+2) ≤ (of x).dens m :=
      (monotone_nat_of_le_succ (f := (of x).dens) (fun _ => of_den_mono)) hlt
    have hne := (hg.trans_le hm).ne
    apply hne
    rw [(conts_eq_reduced_convergent x hx n).2,(conts_eq_reduced_convergent x hx m).2,he]

private theorem convergent_lower_bound (n : ℕ) : ∀ x : ℝ,
    (⌊x⌋:ℚ) ≤ x.convergent n := by
  induction n with
  | zero => intro x; rw [Real.convergent_zero]
  | succ n ih =>
    intro x
    rw [Real.convergent_succ]
    apply le_add_of_nonneg_right
    apply inv_nonneg.mpr
    have hfr : 0 ≤ (Int.fract x)⁻¹ := inv_nonneg.mpr (Int.fract_nonneg x)
    have hfl : 0 ≤ ⌊(Int.fract x)⁻¹⌋ := Int.floor_nonneg.mpr hfr
    exact (by exact_mod_cast hfl : (0:ℚ) ≤ (⌊(Int.fract x)⁻¹⌋:ℚ)) |>.trans (ih _)

theorem cf_convergent_mem_unit (x : ℝ) (hx : x∈Ioo (0:ℝ) 1) (j : ℕ) :
    x.convergent j ∈ Icc (0:ℚ) 1 := by
  have hf : ⌊x⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨hx.1.le,hx.2⟩
  cases j with
  | zero => simp [Real.convergent_zero,hf]
  | succ n =>
    rw [Real.convergent_succ,hf,Int.cast_zero,zero_add]
    have h : 1 ≤ (Int.fract x)⁻¹ := by
      have he : Int.fract x = x := by simp [Int.fract,hf]
      rw [he]
      exact (one_le_inv₀ hx.1).2 hx.2.le
    have hfl : 1 ≤ ⌊(Int.fract x)⁻¹⌋ := by
      exact Int.le_floor.mpr (by exact_mod_cast h)
    have hcf : 1 ≤ ((Int.fract x)⁻¹).convergent n :=
      (by exact_mod_cast hfl : (1:ℚ) ≤ (⌊(Int.fract x)⁻¹⌋:ℚ)) |>.trans (convergent_lower_bound n _)
    refine ⟨inv_nonneg.mpr (zero_le_one.trans hcf), (inv_le_one₀ (zero_lt_one.trans_le hcf)).2 hcf⟩

#print axioms cf_error_sharp_lower
#print axioms cf_convergent_injective
#print axioms cf_convergent_mem_unit
end FlintHills
