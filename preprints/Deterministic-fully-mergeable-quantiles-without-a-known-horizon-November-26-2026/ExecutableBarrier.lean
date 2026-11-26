import CompactorBarrier
import Program

open Filter Finset
open scoped BigOperators Topology
namespace CompatibleCompactor
open DyadicCompactor

/-- Fixed, divisible half-capacities and always-right compaction cannot
guarantee both uniform additive rank error below 1/2 and eventual log²
storage in the total number of inserted keys. The theorem exhibits
failure already on two-value keys. -/
theorem fixed_compatible_compactor_no_log_square
    (B : ℕ → ℕ) (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {ε : ℝ} (hε : 0≤ε) (hε1 : ε<1/2)
    (accuracy : ∀ T : Tree Bool,
      (plainRank false T.input : ℝ) - estimate false (eval B T) ≤ ε*(T.input.length:ℝ)) :
    ∀ C : ℝ, 0 < C → ∀ N₀ : ℕ, ∃ T : Tree Bool,
      N₀ ≤ T.input.length ∧
        C*(1+Real.log (T.input.length:ℝ))^2 < ((eval B T).length:ℝ) := by
  classical
  have hmon : Monotone B := monotone_nat_of_le_succ fun n => Nat.le_of_dvd (pos _) (dvd n)
  have hn : noBadWindow B (2*ε) := by
    intro a L hw
    by_cases hL : L=0
    · simp [hL]; positivity
    obtain ⟨T,hp,hz,hl⟩ := executable_window pos dvd
      (show false≤false by decide) (show false<true by decide) a L (by omega) hw
    have h := accuracy T
    rw [hz,sub_zero] at h
    have H : (T.input.length:ℝ)*(∑ i ∈ range L, 1/(B (a+i):ℝ)) ≤
        (T.input.length:ℝ)*(2*ε) := by
      rw [← hl]
      linarith
    exact (mul_le_mul_left (by exact_mod_cast hp : (0:ℝ)<T.input.length)).mp H
  intro C hC N₀
  by_contra! hstore
  apply windows_exclude_eventual_log_square B pos hmon (by positivity) (by linarith) hn
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with H hH
  have Hp : 0<H := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hH)
  obtain ⟨T,_,_,hcount,hmass⟩ := packed_reachable pos dvd
    (show false≤false by decide) (show false<true by decide) H Hp
  have Hmass : (H:ℝ) ≤ (T.input.length:ℝ) := by
    rw [hmass]
    calc
      (H:ℝ) = ∑ _ ∈ range H, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hB : (1:ℝ)≤B i := by exact_mod_cast pos i
        have h2 : (1:ℝ)≤2^i := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le h2 hB
  have hgoal : N₀ ≤ T.input.length :=
    ((le_max_left _ _).trans hH).trans (by exact_mod_cast Hmass)
  simpa only [packedCount,packedMass,← hcount,← hmass] using hstore T hgoal

#print axioms fixed_compatible_compactor_no_log_square
end CompatibleCompactor
