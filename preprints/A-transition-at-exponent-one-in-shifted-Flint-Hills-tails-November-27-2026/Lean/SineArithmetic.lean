import SineInfiniteTail
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Nat.Totient

open MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators

namespace FlintHills

theorem rat_cast_num_div_den (r : ℚ) :
    (r : ℝ) = (r.num:ℝ)/(r.den:ℝ) := by
  exact_mod_cast r.num_div_den.symm

theorem sine_rat_zero_iff_den_dvd (n : ℕ) (hn : 0 < n) (r : ℚ) :
    Real.sin (Real.pi * ((n:ℝ)*(r:ℝ))) = 0 ↔ r.den ∣ n := by
  constructor
  · intro h
    obtain ⟨m,hm⟩ := Real.sin_eq_zero_iff.mp h
    have he : (n:ℝ)*(r:ℝ) = (m:ℝ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      simpa only [mul_comm (m:ℝ) Real.pi] using hm.symm
    have he' : (r:ℝ) = (m:ℝ)/(n:ℝ) := by
      apply (eq_div_iff (by positivity)).2
      simpa only [mul_comm] using he
    have hq : r = (m:ℚ)/(n:ℚ) := by exact_mod_cast he'
    have hd := Rat.den_dvd m (n:ℤ)
    rw [Rat.divInt_eq_div, Int.cast_natCast, ← hq] at hd
    exact_mod_cast hd
  · rintro ⟨k,rfl⟩
    have hd : (r.den:ℝ) ≠ 0 := by exact_mod_cast r.den_pos.ne'
    have he : (((r.den*k:ℕ):ℝ)*(r:ℝ)) = ((k:ℤ)*r.num:ℤ) := by
      rw [rat_cast_num_div_den, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
      field_simp; ring
    rw [he, mul_comm Real.pi]
    exact Real.sin_int_mul_pi _

noncomputable def prefixRationalPoles (N : ℕ) : Finset ℚ := by
  classical
  exact (Finset.range N).biUnion fun k =>
    (Finset.range (k+2)).image fun a : ℕ => (a:ℚ) / ((k+1:ℕ):ℚ)

theorem prefixRationalPoles_cast (N : ℕ) :
    (prefixRationalPoles N).map ⟨Rat.cast, Rat.cast_injective⟩ = prefixPoles N := by
  classical
  ext a
  simp only [Finset.mem_map, prefixRationalPoles, prefixPoles,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_range, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨r,⟨k,hk,m,hm,rfl⟩,rfl⟩
    exact ⟨k,hk,m,hm,by push_cast; rfl⟩
  · rintro ⟨k,hk,m,hm,rfl⟩
    exact ⟨(m:ℚ)/((k+1:ℕ):ℚ),⟨k,hk,m,hm,rfl⟩,by push_cast; rfl⟩

theorem prefixRationalPoles_mem (N : ℕ) (r : ℚ) :
    r ∈ prefixRationalPoles N ↔ r ∈ Icc (0:ℚ) 1 ∧ r.den ≤ N := by
  classical
  constructor
  · intro hr
    have hcast : (r:ℝ) ∈ prefixPoles N := by
      rw [← prefixRationalPoles_cast]
      exact Finset.mem_map.mpr ⟨r,hr,rfl⟩
    have hb := prefixPoles_subset N hcast
    have hb' : r ∈ Icc (0:ℚ) 1 := ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
    simp only [prefixRationalPoles, Finset.mem_biUnion,Finset.mem_image,Finset.mem_range] at hr
    obtain ⟨k,hk,m,_,rfl⟩ := hr
    refine ⟨hb',le_trans ?_ (by omega : k+1 ≤ N)⟩
    have hd := Rat.den_dvd (m:ℤ) ((k+1:ℕ):ℤ)
    rw [Rat.divInt_eq_div,Int.cast_natCast, Int.cast_natCast] at hd
    have hdd : ((m:ℚ)/((k+1:ℕ):ℚ)).den ∣ k+1 := by exact_mod_cast hd
    exact Nat.le_of_dvd (Nat.succ_pos k) hdd
  · rintro ⟨hr,hN⟩
    have hden := r.den_pos
    have hdenQ : (0:ℚ) < (r.den:ℚ) := by exact_mod_cast hden
    have hn : (0:ℤ) ≤ r.num := by
      have hh := hr.1
      rw [← r.num_div_den, le_div_iff₀ hdenQ, zero_mul] at hh
      exact_mod_cast hh
    have hn' : r.num ≤ (r.den:ℤ) := by
      have hh := hr.2
      rw [← r.num_div_den, div_le_iff₀ hdenQ,one_mul] at hh
      exact_mod_cast hh
    have hcast : (r.num.toNat:ℤ)=r.num := Int.toNat_of_nonneg hn
    have hcast' : (r.num.toNat:ℚ)=(r.num:ℚ) := by exact_mod_cast hcast
    simp only [prefixRationalPoles, Finset.mem_biUnion,Finset.mem_image,Finset.mem_range]
    refine ⟨r.den-1, by omega, r.num.toNat, by omega, ?_⟩
    rw [hcast',show r.den-1+1=r.den by omega,Rat.num_div_den]

#print axioms sine_rat_zero_iff_den_dvd
#print axioms prefixRationalPoles_mem

theorem prefixPoleCoefficient_eq (s t : ℝ) (N : ℕ) (r : ℚ) :
    prefixPoleCoefficient s t N (r:ℝ) =
      ∑ k ∈ Finset.range N, if r.den ∣ k+1 then
        (((k+1:ℕ):ℝ)^(-s)) * (Real.pi*((k+1:ℕ):ℝ))^(-t) else 0 := by
  classical
  unfold prefixPoleCoefficient
  apply Finset.sum_congr rfl
  intro k _
  by_cases h : r.den ∣ k+1
  · rw [if_pos ((sine_rat_zero_iff_den_dvd _ (Nat.succ_pos k) r).2 h), if_pos h]
  · rw [if_neg ((sine_rat_zero_iff_den_dvd _ (Nat.succ_pos k) r).not.mpr h), if_neg h]

private theorem prefixPoleCoefficient_mono (s t : ℝ) (r : ℚ) :
    Monotone (fun N => prefixPoleCoefficient s t N (r:ℝ)) := by
  intro M N h
  simp only [prefixPoleCoefficient_eq]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset.mpr h) (fun i _ _ => by
    split <;> positivity)

noncomputable def ratPoleWeight (s t : ℝ) (N : ℕ) (r : ℚ) : ℝ≥0∞ :=
  if r ∈ Icc (0:ℚ) 1 then
    ENNReal.ofReal (poleSides (r:ℝ) * (prefixPoleCoefficient s t N (r:ℝ))^(1/t)) else 0

theorem ratPoleWeight_mono (s : ℝ) {t : ℝ} (ht : 0 < t) (r : ℚ) :
    Monotone (fun N => ratPoleWeight s t N r) := by
  intro M N h
  unfold ratPoleWeight
  split
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (prefixPoleCoefficient_nonneg s t M _) (prefixPoleCoefficient_mono s t r h)
        (one_div_nonneg.mpr ht.le)) (poleSides_nonneg _))
  · exact le_rfl

theorem ratPoleWeight_eq_zero_of_not_mem (s : ℝ) {t : ℝ} (ht : 0 < t) (N : ℕ) (r : ℚ)
    (hmem : r ∉ prefixRationalPoles N) : ratPoleWeight s t N r = 0 := by
  unfold ratPoleWeight
  split
  · rename_i hr
    have hden : N < r.den := lt_of_not_ge (fun hh => hmem ((prefixRationalPoles_mem N r).2 ⟨hr,hh⟩))
    have hc : prefixPoleCoefficient s t N (r:ℝ) = 0 := by
      rw [prefixPoleCoefficient_eq]
      refine Finset.sum_eq_zero fun k hk => ?_
      apply if_neg
      intro hd
      have h := Nat.le_of_dvd (Nat.succ_pos k) hd
      have hkn := Finset.mem_range.mp hk
      omega
    rw [hc,Real.zero_rpow (one_div_pos.mpr ht).ne',mul_zero,ENNReal.ofReal_zero]
  · rfl

theorem ofReal_sinePrefixConstant_eq_tsum (s : ℝ) {t : ℝ} (ht : 0 < t) (N : ℕ) :
    ENNReal.ofReal (sinePrefixConstant s t N) = ∑' r : ℚ, ratPoleWeight s t N r := by
  rw [tsum_eq_sum (s := prefixRationalPoles N) (fun r => ratPoleWeight_eq_zero_of_not_mem s ht N r),
    sinePrefixConstant, ← prefixRationalPoles_cast N, Finset.sum_map,
    ENNReal.ofReal_sum_of_nonneg]
  · apply Finset.sum_congr rfl
    intro r hr
    unfold ratPoleWeight
    rw [if_pos ((prefixRationalPoles_mem N r).1 hr).1]
    rfl
  · intro r _
    exact mul_nonneg (poleSides_nonneg _)
      (Real.rpow_nonneg (prefixPoleCoefficient_nonneg s t N _) _)

theorem sinePrefixConstant_eq_rational_mass {s t : ℝ} (ht : 1 < t) :
    (⨆ N, sinePrefixConstant s t N) = (∑' r : ℚ, ⨆ N, ratPoleWeight s t N r).toReal := by
  have ht0 := zero_lt_one.trans ht
  have hcomm (f : ℕ → ℚ → ℝ≥0∞) (hf : ∀ r, Monotone (fun N => f N r)) :
      (∑' r : ℚ, ⨆ N, f N r) = ⨆ N, ∑' r : ℚ, f N r := by
    simp_rw [ENNReal.tsum_eq_iSup_sum, ENNReal.finsetSum_iSup_of_monotone hf]
    rw [iSup_comm]
  rw [hcomm _ (ratPoleWeight_mono s ht0), ENNReal.toReal_iSup]
  · congr 1
    funext N
    rw [← ofReal_sinePrefixConstant_eq_tsum s ht0, ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg (fun a _ => mul_nonneg (poleSides_nonneg a)
      (Real.rpow_nonneg (prefixPoleCoefficient_nonneg s t N a) _))
  · intro N; rw [← ofReal_sinePrefixConstant_eq_tsum s ht0]; exact ENNReal.ofReal_ne_top

#print axioms sinePrefixConstant_eq_rational_mass

/-- Positive integer multiples of d, with each index shifted down by one. -/
private def multiplesEquiv (d : ℕ) (hd : 0<d) : ℕ ≃ {k : ℕ // d ∣ k+1} where
  toFun j := ⟨d*(j+1)-1, ⟨j+1, Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.mul_pos hd (Nat.succ_pos j)))⟩⟩
  invFun k := (k.val+1)/d-1
  left_inv j := by
    change (d*(j+1)-1+1)/d-1 = j
    have hm := Nat.mul_pos hd (Nat.succ_pos j)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hm),Nat.mul_div_cancel_left _ hd]
    omega
  right_inv k := by
    apply Subtype.ext
    change d*((k.val+1)/d-1+1)-1=k.val
    have he : d*((k.val+1)/d)=k.val+1 := by
      rw [mul_comm, Nat.div_mul_cancel k.property]
    have hp : 0 < (k.val+1)/d := by
      apply Nat.pos_of_ne_zero
      intro hn
      rw [hn,mul_zero] at he
      omega
    rw [show (k.val+1)/d-1+1=(k.val+1)/d by omega,he]
    omega

noncomputable def shiftedZeta (s : ℝ) : ℝ :=
  ∑' j : ℕ, (((j+1:ℕ):ℝ))^(-s)

private theorem sine_pole_term_factor (s t : ℝ) (n : ℕ) (hn : 0<n) :
    (n:ℝ)^(-s) * (Real.pi*(n:ℝ))^(-t) =
      Real.pi^(-t) * (n:ℝ)^(-(s+t)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.mul_rpow Real.pi_pos.le hn'.le, show -(s+t) = -s + -t by ring,
    Real.rpow_add hn']
  ring

theorem rational_prefix_coefficient_tendsto {s t : ℝ} (hst : 1 < s+t) (r : ℚ) :
    Tendsto (fun N : ℕ => prefixPoleCoefficient s t N (r:ℝ)) atTop
      (𝓝 (Real.pi^(-t) * (r.den:ℝ)^(-(s+t)) * shiftedZeta (s+t))) := by
  classical
  let a (k : ℕ) : ℝ := if r.den ∣ k+1 then
      (((k+1:ℕ):ℝ)^(-s)) * (Real.pi*((k+1:ℕ):ℝ))^(-t) else 0
  have hp₀ : Summable (fun k : ℕ => (k:ℝ)^(-(s+t))) := by
    convert (Real.summable_one_div_nat_rpow.mpr hst) using 1
    ext k
    rw [Real.rpow_neg (Nat.cast_nonneg _),one_div]
  have hp := (summable_nat_add_iff (f := fun k : ℕ => (k:ℝ)^(-(s+t))) 1).mpr hp₀
  have hsa : Summable a := Summable.of_nonneg_of_le
    (fun k => by unfold a; split <;> positivity)
    (fun k => by unfold a; split
                 · rw [sine_pole_term_factor s t _ (Nat.succ_pos k)]
                 · positivity)
    (hp.mul_left (Real.pi^(-t)))
  have hlim : Tendsto (fun N : ℕ => prefixPoleCoefficient s t N (r:ℝ)) atTop
      (𝓝 (∑' k, a k)) := by
    simpa only [prefixPoleCoefficient_eq] using hsa.hasSum.tendsto_sum_nat
  have heq : (∑' k, a k) = Real.pi^(-t) * (r.den:ℝ)^(-(s+t)) * shiftedZeta (s+t) := by
    let g (k : ℕ) : ℝ := ((k+1:ℕ):ℝ)^(-s) * (Real.pi*((k+1:ℕ):ℝ))^(-t)
    let S : Set ℕ := {k | r.den ∣ k+1}
    have ha : a = S.indicator g := by
      funext k; classical
      simp [a,S,g, Set.indicator_apply]
    rw [ha, ← tsum_subtype]
    change (∑' k : {k : ℕ // r.den ∣ k+1}, (g ∘ Subtype.val) k) = _
    rw [← (multiplesEquiv r.den r.den_pos).tsum_eq (g ∘ Subtype.val)]
    rw [shiftedZeta, ← tsum_mul_left]
    apply tsum_congr
    intro k
    change g (r.den*(k+1)-1) = _
    have hpM := Nat.mul_pos r.den_pos (Nat.succ_pos k)
    have he : r.den*(k+1)-1+1=r.den*(k+1) := Nat.sub_add_cancel (Nat.succ_le_of_lt hpM)
    unfold g
    rw [sine_pole_term_factor s t _ (Nat.succ_pos _), Nat.succ_eq_add_one, he, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    ring
  exact heq ▸ hlim

theorem ratPoleWeight_iSup_eq {s t : ℝ} (ht : 0 < t) (hst : 1 < s+t) (r : ℚ) :
    (⨆ N, ratPoleWeight s t N r) =
      if r ∈ Icc (0:ℚ) 1 then ENNReal.ofReal (poleSides (r:ℝ) *
        (Real.pi^(-t) * (r.den:ℝ)^(-(s+t)) * shiftedZeta (s+t))^(1/t)) else 0 := by
  classical
  by_cases hr : r ∈ Icc (0:ℚ) 1
  · have hl := rational_prefix_coefficient_tendsto hst r
    have hh := (ENNReal.tendsto_ofReal (((continuousAt_id.rpow_const (p := 1/t)
      (Or.inr (one_div_nonneg.mpr ht.le))).tendsto.comp hl).const_mul (poleSides (r:ℝ))))
    rw [if_pos hr]
    apply tendsto_nhds_unique (tendsto_atTop_iSup (ratPoleWeight_mono s ht r))
    simpa only [ratPoleWeight, if_pos hr] using hh
  · simp [ratPoleWeight,hr]

#print axioms rational_prefix_coefficient_tendsto
#print axioms ratPoleWeight_iSup_eq

noncomputable def rationalDenominatorMass (p : ℝ) : ℝ≥0∞ :=
  ∑' r : ℚ, if r ∈ Icc (0:ℚ) 1 then
    ENNReal.ofReal (poleSides (r:ℝ) * (r.den:ℝ)^(-(1+p))) else 0

noncomputable def zetaPoleFactor (s t : ℝ) : ℝ :=
  Real.pi⁻¹ * shiftedZeta (s+t)^(1/t)

private theorem zetaPoleFactor_nonneg (s t : ℝ) : 0 ≤ zetaPoleFactor s t := by
  unfold zetaPoleFactor
  exact mul_nonneg (inv_nonneg.mpr Real.pi_pos.le)
    (Real.rpow_nonneg (tsum_nonneg (fun _ => by positivity)) _)

theorem ratPoleWeight_iSup_factor {s t : ℝ} (ht : 0 < t) (hst : 1 < s+t) (r : ℚ) :
    (⨆ N, ratPoleWeight s t N r) =
      ENNReal.ofReal (zetaPoleFactor s t) * (if r ∈ Icc (0:ℚ) 1 then
        ENNReal.ofReal (poleSides (r:ℝ) * (r.den:ℝ)^(-(1+s/t))) else 0) := by
  rw [ratPoleWeight_iSup_eq ht hst]
  split
  · rw [← ENNReal.ofReal_mul (zetaPoleFactor_nonneg s t)]
    congr 1
    have hd : (0:ℝ) ≤ (r.den:ℝ) := Nat.cast_nonneg _
    have hz : 0 ≤ shiftedZeta (s+t) := tsum_nonneg (fun _ => by positivity)
    unfold zetaPoleFactor
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg hd _)) hz,
      Real.mul_rpow (Real.rpow_nonneg Real.pi_pos.le _) (Real.rpow_nonneg hd _),
      ← Real.rpow_mul Real.pi_pos.le, ← Real.rpow_mul hd,
      show (-t)*(1/t)= -1 by field_simp,
      show (-(s+t))*(1/t)= -(1+s/t) by field_simp; ring,
      Real.rpow_neg_one]
    ring
  · simp

/-- Exact arithmetic sine tail law, as a sum over reduced rational poles. -/
theorem sine_infinite_tail_rational {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    Tendsto (scaledFullTail s t) atTop
      (𝓝 (zetaPoleFactor s t * (rationalDenominatorMass (s/t)).toReal)) := by
  have ht0 := zero_lt_one.trans ht
  have hs : 1 < s+t := by linarith
  have h := sine_infinite_tail ht hst
  rw [sinePrefixConstant_eq_rational_mass ht] at h
  simp_rw [ratPoleWeight_iSup_factor ht0 hs] at h
  rw [ENNReal.tsum_mul_left, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zetaPoleFactor_nonneg s t)] at h
  exact h

#print axioms sine_infinite_tail_rational

private def coprimeResidues (d : ℕ) : Finset ℕ :=
  (Finset.range (d+1)).filter fun a => (d+1).Coprime a

private theorem den_nat_div_of_coprime {a d : ℕ} (hd : 0 < d) (h : d.Coprime a) :
    ((a:ℚ)/(d:ℚ)).den = d := by
  have h1 : (0:ℤ) < (d:ℤ) := by exact_mod_cast hd
  have h2 : (a:ℤ).natAbs.Coprime (d:ℤ).natAbs := by simpa using h.symm
  have hh := Rat.den_div_eq_of_coprime h1 h2
  simp only [Int.cast_natCast] at hh
  exact Int.ofNat.inj hh

private noncomputable def residuesToRat : (Σ d : ℕ, ↥(coprimeResidues d)) →
    ↥(Ico (0:ℚ) 1) := fun v =>
  ⟨(v.2.val:ℚ)/((v.1+1:ℕ):ℚ), by
    have hlt : v.2.val < v.1+1 := Finset.mem_range.mp (Finset.mem_filter.mp v.2.property).1
    have hd : (0:ℚ) < ((v.1+1:ℕ):ℚ) := by positivity
    exact ⟨div_nonneg (Nat.cast_nonneg _) hd.le, (div_lt_one hd).mpr (by exact_mod_cast hlt)⟩⟩

private theorem residuesToRat_den (v : Σ d : ℕ, ↥(coprimeResidues d)) :
    (residuesToRat v).val.den = v.1+1 :=
  den_nat_div_of_coprime (Nat.succ_pos _) (Finset.mem_filter.mp v.2.property).2

private theorem residuesToRat_bijective : Function.Bijective residuesToRat := by
  constructor
  · rintro ⟨d,a⟩ ⟨e,b⟩ h
    have heq : d+1=e+1 := by rw [← residuesToRat_den ⟨d,a⟩, ← residuesToRat_den ⟨e,b⟩,h]
    have hd : d=e := Nat.succ_inj.mp heq
    subst e
    have ha : a.val=b.val := by
      have hq := congrArg Subtype.val h
      change (a.val:ℚ)/((d+1:ℕ):ℚ)=(b.val:ℚ)/((d+1:ℕ):ℚ) at hq
      exact_mod_cast (div_left_inj' (by positivity : ((d+1:ℕ):ℚ) ≠ 0)).mp hq
    rw [Subtype.ext ha]
  · rintro ⟨r,hr⟩
    have hd := r.den_pos
    have hdq : (0:ℚ)<(r.den:ℚ) := by exact_mod_cast hd
    have hn : (0:ℤ) ≤ r.num := by
      have hh : (0:ℚ) ≤ r := hr.1
      rw [← r.num_div_den,le_div_iff₀ hdq,zero_mul] at hh
      exact_mod_cast hh
    have hn' : r.num < (r.den:ℤ) := by
      have hh : r < (1:ℚ) := hr.2
      rw [← r.num_div_den,div_lt_iff₀ hdq,one_mul] at hh
      exact_mod_cast hh
    have hent : r.den-1+1=r.den := Nat.sub_add_cancel (Nat.succ_le_of_lt hd)
    have hnum : (r.num.toNat:ℤ)=r.num := Int.toNat_of_nonneg hn
    have ha : r.num.toNat ∈ coprimeResidues (r.den-1) := by
      simp only [coprimeResidues,Finset.mem_filter,Finset.mem_range,hent]
      have hcop : r.den.Coprime r.num.natAbs := r.reduced.symm
      have he : r.num.natAbs = r.num.toNat := by
        simpa only [Int.natAbs_natCast] using (congrArg Int.natAbs hnum).symm
      exact ⟨by omega,he ▸ hcop⟩
    refine ⟨⟨r.den-1,⟨r.num.toNat,ha⟩⟩, Subtype.ext ?_⟩
    change (r.num.toNat:ℚ)/((r.den-1+1:ℕ):ℚ)=r
    rw [hent,show (r.num.toNat:ℚ)=(r.num:ℚ) by exact_mod_cast hnum,r.num_div_den]

private noncomputable def openRightDenominatorMass (p : ℝ) : ℝ≥0∞ :=
  ∑' r : ↥(Ico (0:ℚ) 1), ENNReal.ofReal (((r.val.den):ℝ)^(-(1+p)))

theorem openRightDenominatorMass_eq_totient (p : ℝ) :
    openRightDenominatorMass p =
      ∑' d : ℕ, ENNReal.ofReal ((((d+1:ℕ).totient:ℕ):ℝ) *
        ((d+1:ℕ):ℝ)^(-(1+p))) := by
  let e := Equiv.ofBijective residuesToRat residuesToRat_bijective
  unfold openRightDenominatorMass
  rw [← e.tsum_eq]
  rw [ENNReal.tsum_sigma (fun d (a : ↥(coprimeResidues d)) =>
    ENNReal.ofReal (((e ⟨d,a⟩).val.den:ℝ)^(-(1+p))))]
  apply tsum_congr
  intro d
  have hden (a : ↥(coprimeResidues d)) : (e ⟨d,a⟩).val.den = d+1 := residuesToRat_den _
  simp_rw [hden]
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Fintype.card_coe, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1

#print axioms openRightDenominatorMass_eq_totient

theorem rationalDenominatorMass_eq_twice_openRight (p : ℝ) :
    rationalDenominatorMass p = 2 * openRightDenominatorMass p := by
  classical
  let C (r : ℚ) : ℝ≥0∞ := if r ∈ Icc (0:ℚ) 1 then
    ENNReal.ofReal (poleSides (r:ℝ) * (r.den:ℝ)^(-(1+p))) else 0
  let D (r : ℚ) : ℝ≥0∞ := if r ∈ Ico (0:ℚ) 1 then
    2 * ENNReal.ofReal ((r.den:ℝ)^(-(1+p))) else 0
  have hD : 2 * openRightDenominatorMass p = ∑' r : ℚ, D r := by
    rw [openRightDenominatorMass,tsum_subtype (Ico (0:ℚ) 1)
      (fun r : ℚ => ENNReal.ofReal ((r.den:ℝ)^(-(1+p)))), ← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro r
    by_cases hr : r ∈ Ico (0:ℚ) 1
    · simp only [D, Set.indicator_apply, if_pos hr]
    · simp only [D, Set.indicator_apply, if_neg hr, mul_zero]
  change (∑' r : ℚ, C r) = _
  let E : Finset ℚ := {0,1}
  have hsplit (f : ℚ → ℝ≥0∞) :
      (∑' r : ℚ, f r) = f 0 + f 1 + ∑' (r : ↥((E : Set ℚ)ᶜ)), f r.val := by
    rw [← ENNReal.summable.tsum_add_tsum_compl (f := f) (s := (E : Set ℚ)) ENNReal.summable]
    rw [tsum_subtype (E : Set ℚ) f]
    rw [tsum_eq_sum (f := (E : Set ℚ).indicator f) (s := E) (fun r hr =>
      Set.indicator_of_not_mem (show r ∉ (E : Set ℚ) from hr) f)]
    have hh : (∑ r ∈ E, (E : Set ℚ).indicator f r) = ∑ r ∈ E, f r := by
      exact Finset.sum_congr rfl (fun r hr => Set.indicator_of_mem hr _)
    rw [hh,show E = {0,1} by rfl,Finset.sum_pair (by norm_num : (0:ℚ) ≠ 1)]
  rw [hD, hsplit C, hsplit D]
  have hC0 : C 0 = 1 := by simp [C, poleSides]
  have hC1 : C 1 = 1 := by simp [C, poleSides]
  have hD0 : D 0 = 2 := by simp [D]
  have hD1 : D 1 = 0 := by simp [D]
  simp only [hC0,hC1,hD0,hD1,add_zero,show (1:ℝ≥0∞)+1=2 by norm_num]
  congr 1
  apply tsum_congr
  intro x
  let r : ℚ := x.val
  change C r = D r
  have h0 : r ≠ 0 := fun h => x.property (by simp [E,r] at h ⊢; simp [h])
  have h1 : r ≠ 1 := fun h => x.property (by simp [E,r] at h ⊢; simp [h])
  have hEq : r ∈ Icc (0:ℚ) 1 ↔ r ∈ Ico (0:ℚ) 1 := ⟨
    fun h => ⟨h.1, lt_of_le_of_ne h.2 h1⟩,fun h => ⟨h.1,h.2.le⟩⟩
  have h0' : (r:ℝ) ≠ 0 := fun h => h0 (Rat.cast_eq_zero.mp h)
  have h1' : (r:ℝ) ≠ 1 := fun h => h1 (Rat.cast_injective (h.trans Rat.cast_one.symm))
  by_cases hr : r ∈ Ico (0:ℚ) 1
  · simp only [h0,h1,if_false,C,D,hEq,hr,if_true,poleSides,h0',h1',or_self]
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2)]
    congr 1
    norm_num
  · simp only [C,D,if_neg hr,if_neg (fun h => hr (hEq.mp h))]

noncomputable def totientPoleSeries (p : ℝ) : ℝ :=
  ∑' d : ℕ, ((((d+1:ℕ).totient:ℕ):ℝ) * ((d+1:ℕ):ℝ)^(-(1+p)))

theorem totientPoleSeries_summable {p : ℝ} (hp : 1 < p) :
    Summable (fun d : ℕ => ((((d+1:ℕ).totient:ℕ):ℝ) * ((d+1:ℕ):ℝ)^(-(1+p)))) := by
  have hp' : Summable (fun d : ℕ => (d:ℝ)^(-p)) := by
    convert (Real.summable_one_div_nat_rpow.mpr hp) using 1
    ext d; rw [Real.rpow_neg (Nat.cast_nonneg _),one_div]
  have hs := (summable_nat_add_iff (f := fun d : ℕ => (d:ℝ)^(-p)) 1).mpr hp'
  apply Summable.of_nonneg_of_le (fun d => by positivity) _ hs
  intro d
  have hpos : 0 < ((d+1:ℕ):ℝ) := by positivity
  calc
    _ ≤ ((d+1:ℕ):ℝ)*((d+1:ℕ):ℝ)^(-(1+p)) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.totient_le (d+1)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one ((d+1:ℕ):ℝ)]
      rw [← Real.rpow_add hpos, show 1+ -(1+p) = -p by ring]

theorem rationalDenominatorMass_toReal_eq_totient {p : ℝ} (hp : 1 < p) :
    (rationalDenominatorMass p).toReal = 2 * totientPoleSeries p := by
  rw [rationalDenominatorMass_eq_twice_openRight,openRightDenominatorMass_eq_totient,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (totientPoleSeries_summable hp)]
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (tsum_nonneg (fun _ => by positivity))]
  simp [totientPoleSeries]

/-- Exact infinite tail asymptotic with an explicit totient-series constant. -/
theorem sine_infinite_tail_totient {s t : ℝ} (ht : 1 < t) (hst : t < s) :
    Tendsto (scaledFullTail s t) atTop
      (𝓝 (zetaPoleFactor s t * (2 * totientPoleSeries (s/t)))) := by
  have hp : 1 < s/t := (lt_div_iff₀ (zero_lt_one.trans ht)).2 (by simpa using hst)
  simpa only [rationalDenominatorMass_toReal_eq_totient hp] using
    sine_infinite_tail_rational ht hst

#print axioms rationalDenominatorMass_toReal_eq_totient
#print axioms sine_infinite_tail_totient
end FlintHills
