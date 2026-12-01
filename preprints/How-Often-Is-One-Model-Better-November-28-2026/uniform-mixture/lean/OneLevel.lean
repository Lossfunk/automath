import PilotAverage
import Mathlib.Algebra.GeomSum

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T : Type*}
abbrev LevelOutput := ℝ × ℕ

def rawLevel (i : T) (origin Δ : ℝ) (m : ℕ) : ℕ → PairTree T LevelOutput
  | 0 => pilotTree i m fun k =>
      let b := baseBatch m k
      batchTree i b fun z => .stop (smoothed origin Δ (z/(b:ℝ)),m+b)
  | u+1 => pilotTree i m fun k =>
      let b := baseBatch m k*2^u
      twoBatchTree i b fun x y => .stop (correction origin Δ b x y,m+2*b)

def pilotMean (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m u : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (m+1),bin (discordance P i) m k *
    meanAt P i origin Δ (baseBatch m k*2^u)

theorem rawLevel_mean_zero (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m : ℕ) :
    (rawLevel i origin Δ m 0).expect P Prod.fst=pilotMean P i origin Δ m 0 := by
  simp only [rawLevel,pilot_count_law,batch_law,PairTree.expect,pilotMean,meanAt,pow_zero,mul_one]

theorem rawLevel_mean_succ (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m u : ℕ) :
    (rawLevel i origin Δ m (u+1)).expect P Prod.fst =
    pilotMean P i origin Δ m (u+1)-pilotMean P i origin Δ m u := by
  simp only [rawLevel,pilot_count_law,twoBatch_law,PairTree.expect,correction_expected,pilotMean,
    mul_sub,Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  congr 2
  rw [pow_succ]
  ac_rfl

theorem rawLevel_second_zero (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m : ℕ) :
    (rawLevel i origin Δ m 0).expect P (fun x => x.1^2) ≤ 1 := by
  simp only [rawLevel,pilot_count_law,batch_law,PairTree.expect]
  calc
    _ ≤ ∑ k ∈ Finset.range (m+1), bin (discordance P i) m k*1 := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _
        (bin_nonneg _ (discordance_bounds P i).1 (discordance_bounds P i).2 _ _)
      rw [← walk_const (P.mass i) signed (P.total i) (baseBatch m k) 1]
      apply walk_le _ _ (P.nonneg i)
      intro z
      exact pow_le_one₀ (ramp_unit _).1 (ramp_unit _).2
    _ = _ := by simp only [mul_one,bin_total]

theorem rawLevel_second_succ (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (hd : 0 < Δ)
    (m u : ℕ) (hm : 0 < m) (hscale : 1 ≤ (m:ℝ)*Δ) :
    (rawLevel i origin Δ m (u+1)).expect P (fun x => x.1^2) ≤ 32/(4:ℝ)^u := by
  simp only [rawLevel,pilot_count_law,twoBatch_law,PairTree.expect]
  exact pilot_average_second P i origin Δ hd m u hm hscale

theorem walk2_const (P : OutcomeLaw T) (i : T) (n : ℕ) (c : ℝ) :
    walk2 P i n (fun _ _ => c) = c := by
  exact (walk2_left P i n (fun _ => c)).trans (walk_const _ _ (P.total i) _ _)

theorem rawLevel_cost (P : OutcomeLaw T) (i : T) (origin Δ : ℝ) (m u : ℕ) :
    (rawLevel i origin Δ m u).expect P (fun x => (x.2:ℝ)) =
    (m:ℝ)+(2:ℝ)^u*((m:ℝ)+(m:ℝ)^2*discordance P i) := by
  have h (n : ℕ) :
      (∑ k ∈ Finset.range (m+1),bin (discordance P i) m k *
        ((m:ℝ)+(2:ℝ)^n*(baseBatch m k:ℝ))) =
      (m:ℝ)+(2:ℝ)^n*((m:ℝ)+(m:ℝ)^2*discordance P i) := by
    have hh (k : ℕ) : bin (discordance P i) m k*((m:ℝ)+(2:ℝ)^n*(baseBatch m k:ℝ)) =
        bin (discordance P i) m k*(m:ℝ)+(2:ℝ)^n*(bin (discordance P i) m k*(baseBatch m k:ℝ)) := by ring
    simp only [hh,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,
      bin_total,one_mul,bin_base_cost]
  cases u with
  | zero =>
    simp only [rawLevel,pilot_count_law,batch_law,PairTree.expect,walk_const _ _ (P.total i),Nat.cast_add]
    simpa only [pow_zero,one_mul] using h 0
  | succ u =>
    simp only [rawLevel,pilot_count_law,twoBatch_law,PairTree.expect,walk2_const,
      Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    have hp (k : ℕ) : (m:ℝ)+2*((baseBatch m k:ℝ)*2^u) =
      (m:ℝ)+2^(u+1)*(baseBatch m k:ℝ) := by rw [pow_succ]; ring
    simpa only [hp] using h (u+1)

end PairedDiscordance
#print axioms PairedDiscordance.rawLevel_mean_succ
#print axioms PairedDiscordance.rawLevel_cost
