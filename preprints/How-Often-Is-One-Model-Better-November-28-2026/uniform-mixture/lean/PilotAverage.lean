import Mathlib.Algebra.BigOperators.Field
import LevelControl

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T : Type*}

theorem pilot_level_scale (v Δ : ℝ) (hv : 0 ≤ v) (hd : 0 < Δ)
    (m k u : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    let b := (baseBatch m k * 2^u : ℕ)
    (12*(b:ℝ)^2*v^2+8*(b:ℝ)*v)/((b:ℝ)^4*Δ^4) ≤
      (12*(inverseScale v Δ m k)^2+8*inverseScale v Δ m k)/(4:ℝ)^u := by
  let z := (baseBatch m k:ℝ)
  let t := (2:ℝ)^u
  let R := inverseScale v Δ m k
  have hz : 0 < z := by dsimp [z,baseBatch]; positivity
  have ht : 1 ≤ t := one_le_pow₀ (by norm_num)
  have ht' : 0 < t := by linarith
  have hR : 0 ≤ R := by dsimp [R,inverseScale]; positivity
  have H : 1 ≤ z*Δ := by
    dsimp [z,baseBatch]
    push_cast
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ)≤(k:ℝ)+1 by linarith [Nat.cast_nonneg (α:=ℝ) k])
      (show 0≤(m:ℝ)*Δ by positivity)
    nlinarith only [hscale,hh]
  have H' : 1 ≤ (z*Δ)^2 := one_le_pow₀ H
  have heq : (4:ℝ)^u = t^2 := by
    dsimp [t]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  change (12*((baseBatch m k*2^u:ℕ):ℝ)^2*v^2+8*((baseBatch m k*2^u:ℕ):ℝ)*v)/
      (((baseBatch m k*2^u:ℕ):ℝ)^4*Δ^4) ≤ _
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  change (12*(z*t)^2*v^2+8*(z*t)*v)/((z*t)^4*Δ^4) ≤ _
  rw [heq,add_div]
  have hfirst : 12*(z*t)^2*v^2/((z*t)^4*Δ^4) = 12*R^2/t^2 := by
    dsimp [R,inverseScale,z] at *
    field_simp [hz.ne',ht'.ne',hd.ne']
    <;> ring
  have hsecond : 8*(z*t)*v/((z*t)^4*Δ^4)=8*R/((z*Δ)^2*t^3) := by
    dsimp [R,inverseScale,z] at *
    field_simp [hz.ne',ht'.ne',hd.ne']
    <;> ring
  rw [hfirst,hsecond,add_div]
  apply add_le_add_left
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  have hh := mul_le_mul_of_nonneg_right
    (one_le_mul_of_one_le_of_one_le H' ht) (show 0≤t^2 from sq_nonneg _)
  nlinarith only [hh]

theorem pilot_average_second (P : OutcomeLaw T) (i : T) (origin Δ : ℝ)
    (hd : 0 < Δ) (m u : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    (∑ k ∈ Finset.range (m+1), bin (discordance P i) m k *
      walk2 P i (baseBatch m k*2^u)
        (fun x y => (correction origin Δ (baseBatch m k*2^u) x y)^2)) ≤ 32/(4:ℝ)^u := by
  let v := discordance P i
  have hv := discordance_bounds P i
  have H := batch_inverse_bounds v Δ hv.1 hv.2 hd m hm hscale
  apply le_trans (Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (m+1)) =>
    mul_le_mul_of_nonneg_left
      ((correction_second P i origin Δ (baseBatch m k*2^u)).trans
        (pilot_level_scale v Δ hv.1 hd m k u hm hscale)) (bin_nonneg v hv.1 hv.2 m k)))
  simp only [← mul_div_assoc, ← Finset.sum_div] -- move the common level scale out
  -- Treat the two inverse moments separately.
  have h (k : ℕ) :
      bin v m k*(12*(inverseScale v Δ m k)^2+8*inverseScale v Δ m k) =
      12*(bin v m k*(inverseScale v Δ m k)^2)+8*(bin v m k*inverseScale v Δ m k) := by ring
  simp only [h,Finset.sum_add_distrib,← Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [H.1,H.2]


theorem pilot_average_bias (P : OutcomeLaw T) (i : T) (origin Δ : ℝ)
    (hd : 0 < Δ) (m J : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    |(∑ k ∈ Finset.range (m+1),bin (discordance P i) m k *
      meanAt P i origin Δ (baseBatch m k*2^J)) -
      smoothed origin Δ (pairedMean P i)| ≤ 4/(2:ℝ)^J := by
  let v := discordance P i
  let g := smoothed origin Δ (pairedMean P i)
  let c := 4/(2:ℝ)^J
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hv := discordance_bounds P i
  have H := (batch_inverse_bounds v Δ hv.1 hv.2 hd m hm hscale).1
  have hh (k : ℕ) :
      |meanAt P i origin Δ (baseBatch m k*2^J)-g| ≤ c*inverseScale v Δ m k := by
    have hb : 0 < baseBatch m k*2^J := by unfold baseBatch; positivity
    have h := smooth_bias_bound P i origin Δ hd _ hb
    change _ ≤ 4*v/(((baseBatch m k*2^J:ℕ):ℝ)*Δ^2) at h
    rw [show 4*v/(((baseBatch m k*2^J:ℕ):ℝ)*Δ^2)=c*inverseScale v Δ m k by
      simp only [c,inverseScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,div_eq_mul_inv,mul_inv]
      ring] at h
    exact h
  have hsum : (∑ k ∈ Finset.range (m+1),bin v m k *
      meanAt P i origin Δ (baseBatch m k*2^J))-g =
      ∑ k ∈ Finset.range (m+1),bin v m k*(meanAt P i origin Δ (baseBatch m k*2^J)-g) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,bin_total,one_mul]
  change |(∑ k ∈ Finset.range (m+1),bin v m k * meanAt P i origin Δ (baseBatch m k*2^J))-g| ≤ c
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1),bin v m k*(c*inverseScale v Δ m k) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (bin_nonneg v hv.1 hv.2 m k)]
      exact mul_le_mul_of_nonneg_left (hh k) (bin_nonneg v hv.1 hv.2 m k)
    _ = c*(∑ k ∈ Finset.range (m+1),bin v m k*inverseScale v Δ m k) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ ≤ c := mul_le_of_le_one_right hc H

end PairedDiscordance
#print axioms PairedDiscordance.pilot_average_second
#print axioms PairedDiscordance.pilot_average_bias
