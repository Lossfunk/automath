import RateRemainder
import SigmaInterpretation

open MeasureTheory Filter Set Function
open scoped ENNReal Topology BigOperators
namespace FlintHills

theorem proxyMassReal_rate {p : ℝ} (hp : 1<p) {N : ℕ} (hN : 0<N) :
    proxyMassReal p N ≤ 2*((N:ℝ)^(1-p)/(p-1)) := by
  let R : Set ℚ := {r | r ∈ Icc (0:ℚ) 1 ∧ N<r.den}
  let g (r : ℚ) := if N<r.den then proxyMassWeight p r else 0
  have hnonneg (r : ℚ) : 0≤proxyMassWeight p r := by
    unfold proxyMassWeight
    split <;> positivity
  have hgs : Summable g := by
    apply Summable.of_nonneg_of_le (g := g) (f := proxyMassWeight p)
    · intro r; unfold g; split <;> simp [hnonneg]
    · intro r; unfold g; split <;> simp [hnonneg]
    · exact proxyMassWeight_summable hp
  have hgn (r : ℚ) : 0≤g r := by unfold g; split <;> simp [hnonneg]
  have hdom : (∑' r : ℚ, ENNReal.ofReal (g r)) =
      ∑' r : ↥R, ENNReal.ofReal (2*(r.val.den:ℝ)^(-(1+p))) := by
    rw [tsum_subtype R (fun r : ℚ => ENNReal.ofReal (2*(r.den:ℝ)^(-(1+p))))]
    apply tsum_congr
    intro r
    by_cases hr : r∈R
    · simp only [Set.indicator_of_mem hr, g, proxyMassWeight, if_pos hr.1, if_pos hr.2]
    · rw [Set.indicator_of_not_mem hr]
      by_cases h : N<r.den
      · have hx : r∉Icc (0:ℚ) 1 := fun hh => hr ⟨hh,h⟩
        simp only [g, proxyMassWeight, if_pos h, if_neg hx, ENNReal.ofReal_zero]
      · simp [g,h]
  have hnum0 (r : ↥R) : 0≤r.val.num := by
    have hq : (0:ℚ)<(r.val.den:ℚ) := by exact_mod_cast r.val.den_pos
    have hh := r.property.1.1
    rw [← r.val.num_div_den,le_div_iff₀ hq,zero_mul] at hh
    exact_mod_cast hh
  have hnumlt (r : ↥R) : r.val.num<r.val.den := by
    have hq : (0:ℚ)<(r.val.den:ℚ) := by exact_mod_cast r.val.den_pos
    have hn1 : r.val≠1 := by
      intro e
      have h := r.property.2
      rw [e] at h
      have he : (1:ℚ).den=1 := by norm_num
      rw [he] at h
      omega
    have hh := lt_of_le_of_ne r.property.1.2 hn1
    rw [← r.val.num_div_den,div_lt_iff₀ hq,one_mul] at hh
    exact_mod_cast hh
  have hidx (r : ↥R) : r.val.den-N-1+N+1=r.val.den := by
    have h := r.property.2
    omega
  let U := Σ d : ℕ, Fin (d+N+1)
  let f : ↥R → U := fun r => ⟨r.val.den-N-1,
    ⟨r.val.num.toNat, by
      rw [hidx r]
      have he := Int.toNat_of_nonneg (hnum0 r)
      have ht := hnumlt r
      omega⟩⟩
  have hf : Injective f := by
    intro a b h
    apply Subtype.ext
    have h1 : a.val.den-N-1=b.val.den-N-1 := congrArg Sigma.fst h
    have h2 : a.val.num.toNat=b.val.num.toNat := congrArg (fun x : U => x.2.val) h
    have hd : a.val.den=b.val.den := by
      calc
        _ = a.val.den-N-1+N+1 := (hidx a).symm
        _ = b.val.den := by rw [h1,hidx b]
    have ha := Int.toNat_of_nonneg (hnum0 a)
    have hb := Int.toNat_of_nonneg (hnum0 b)
    have hn : a.val.num=b.val.num := by rw [← ha,← hb,h2]
    rw [← a.val.num_div_den,← b.val.num_div_den,hn,hd]
  let W (d : ℕ) : ℝ≥0∞ := ENNReal.ofReal (2*((d+N+1:ℕ):ℝ)^(-(1+p)))
  let F : U → ℝ≥0∞ := fun u => W u.1
  have hsum :
      (∑' r : ↥R, ENNReal.ofReal (2*(r.val.den:ℝ)^(-(1+p)))) ≤ ∑' u : U, F u := by
    have he : (fun r : ↥R => ENNReal.ofReal (2*(r.val.den:ℝ)^(-(1+p)))) =
        fun r => F (f r) := by
      funext r
      change ENNReal.ofReal (2*(r.val.den:ℝ)^(-(1+p))) =
        ENNReal.ofReal (2*((r.val.den-N-1+N+1:ℕ):ℝ)^(-(1+p)))
      rw [hidx]
    rw [he]
    exact ENNReal.tsum_comp_le_tsum_of_injective hf F
  have hW :
      (∑' u : U, F u) = ∑' d : ℕ, ENNReal.ofReal (2*((d+N+1:ℕ):ℝ)^(-p)) := by
    rw [ENNReal.tsum_sigma' F]
    apply tsum_congr
    intro d
    rw [tsum_fintype]
    change (∑ _ : Fin (d+N+1), W d) = _
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    unfold W
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    have hP : 0<((d+N+1:ℕ):ℝ) := by positivity
    rw [mul_left_comm]
    nth_rw 1 [← Real.rpow_one ((d+N+1:ℕ):ℝ)]
    rw [← Real.rpow_add hP,show (1:ℝ)+ -(1+p)=-p by ring]
  have hs0 : Summable (fun j : ℕ => (j:ℝ)^(-p)) := by
    convert (Real.summable_one_div_nat_rpow.mpr hp) using 1
    ext j
    rw [Real.rpow_neg (Nat.cast_nonneg _),one_div]
  have hs : Summable (fun d : ℕ => 2*((d+N+1:ℕ):ℝ)^(-p)) := by
    simpa only [Nat.add_assoc] using
      ((summable_nat_add_iff (f := fun j : ℕ => (j:ℝ)^(-p)) (N+1)).mpr hs0).mul_left 2
  have hr := hdom.le.trans hsum
  rw [hW,← ENNReal.ofReal_tsum_of_nonneg hgn hgs,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hs] at hr
  have hh := (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg (fun _ => by positivity))).mp hr
  unfold proxyMassReal
  rw [tsum_mul_left] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (pseries_tail_bound hp hN) (by norm_num))

theorem sigmaRestConstant_rate {s t : ℝ} (ht : 1<t) (hst : t<s) {N : ℕ} (hN : 0<N) :
    sigmaRestConstant s t N ≤
      ((1/(1-1/t))*(2/(s/t-1)))*(N:ℝ)^(1-s/t) := by
  have ht0 : 0<t := by linarith
  have hp : 1<s/t := (lt_div_iff₀ ht0).mpr (by simpa using hst)
  have hC : 0≤(1/(1-1/t):ℝ) :=
    one_div_nonneg.mpr (sub_nonneg.mpr ((div_le_iff₀ ht0).2 (by simpa using ht.le)))
  unfold sigmaRestConstant
  convert mul_le_mul_of_nonneg_left (proxyMassReal_rate hp hN) hC using 1
  ring

#print axioms proxyMassReal_rate
#print axioms sigmaRestConstant_rate
end FlintHills
