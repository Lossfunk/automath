import Main

noncomputable section
open scoped BigOperators Polynomial
namespace Leaderboard

theorem binomial_half (r d : ℕ) (hd : 0 < d) (L : ℝ)
    (hL : 0 ≤ L) (h1 : L ≤ 1) (hb : 12*(r:ℝ)*L ≤ (d:ℝ)) :
    (((2*r).choose d : ℕ):ℝ) * L^(d+1) ≤ (1/2:ℝ)^d := by
  have hexp : Real.exp 1 ≤ 3 := by
    have h := Real.exp_bound' (x:=1) (by norm_num) (by norm_num) (n:=3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    linarith
  have hdiv : (d:ℝ)^d / (d.factorial:ℝ) ≤ (3:ℝ)^d := by
    have h := Real.pow_div_factorial_le_exp (d:ℝ) (by positivity) d
    have hed : Real.exp (d:ℝ) = Real.exp 1 ^ d := by
      simpa using Real.exp_nat_mul 1 d
    rw [hed] at h
    exact h.trans (pow_le_pow_left₀ (by positivity) hexp _)
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hfac : 0 < (d.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos d
  have hc : (3:ℝ) * (2*r:ℕ) * L / (d:ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ hdR).mpr
    push_cast
    nlinarith only [hb]
  calc
    _ ≤ (((2*r).choose d : ℕ):ℝ) * L^d := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) h1) (by positivity)
    _ ≤ ((2*r:ℕ):ℝ)^d / (d.factorial:ℝ) * L^d :=
      mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div d (2*r)) (by positivity)
    _ = ((((2*r:ℕ):ℝ)*L/(d:ℝ))^d) * ((d:ℝ)^d / (d.factorial:ℝ)) := by
      rw [div_pow, mul_pow]
      field_simp
    _ ≤ ((((2*r:ℕ):ℝ)*L/(d:ℝ))^d) * (3:ℝ)^d :=
      mul_le_mul_of_nonneg_left hdiv (by positivity)
    _ = (3 * ((2*r:ℕ):ℝ) * L / (d:ℝ))^d := by rw [← mul_pow]; congr 1; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) hc d

variable {I Seed : Type*} [Fintype I] [DecidableEq I] [Fintype Seed] {n r : ℕ}
open QueryTree

/-- A parameterized quarter-probability bound; the inequality on d is
satisfied by taking d to be the ceiling of log₂(4N) for N≥1. -/
theorem per_user_quarter (γ : ℝ) (hγ : 0 < γ) (d k : ℕ) (hd : 0 < d) (hk₀ : 0 < k)
    (hN : 4 * Fintype.card I ≤ 2^d) (hm : 2*k ≤ n+1)
    (hL : 2*γ*(d:ℝ)^2 ≤ (k:ℝ)) (hr : 24*γ*(d:ℝ)*(r:ℝ) ≤ (k:ℝ))
    (w : Seed → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1)
    (t : Seed → QueryTree (RankQuery I n) (Committee n))
    (hk : ∀ j v, (run (answer v) (t j)).card ≤ k) (ht : ∀ j, capped (t j) r) :
    let L := 2*γ*(d:ℝ)^2/(k:ℝ)
    ∃ (μ : ℝ[X] →ₗ[ℝ] ℝ) (a : Fin (n+1)),
      (∀ v, 0 ≤ markedWeight L μ n a v) ∧
      (∑ v, markedWeight L μ n a v) = 1 ∧
      (∀ v : BallotData n, Function.Injective (markedScore v)) ∧
      1/4 ≤ ∑ j, w j * eventMass (panelMass L μ (fun _ : I => a)) (fun v =>
          let W := run (answer v) (t j)
          a ∉ W ∧ 2*γ/(k:ℝ) ≤ markedBlocking L μ a W) := by
  let L := 2*γ*(d:ℝ)^2/(k:ℝ)
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk₀
  have hpos : 0 ≤ L := by dsimp [L]; positivity
  have hone : L ≤ 1 := (div_le_one hp).mpr hL
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hh : 12*(r:ℝ)*L ≤ (d:ℝ) := by
    -- Clear k; the remaining inequality is exactly hr multiplied by d.
    dsimp only [L]
    rw [← mul_div_assoc, div_le_iff₀ hp]
    have hh := mul_le_mul_of_nonneg_right hr hdR.le
    nlinarith only [hh]
  have hs : d-1+1 = d := by omega
  have hs' : d-1+2 = d+1 := by omega
  have hdiv : ((d-1:ℕ):ℝ)+1 = (d:ℝ) := by exact_mod_cast hs
  have hspike : L / (((d-1:ℕ):ℝ)+1)^2 = 2*γ/(k:ℝ) := by
    rw [hdiv]
    dsimp [L]
    field_simp <;> ring
  obtain ⟨μ,a,hn,hsum,hi,h⟩ := per_user_blocking L hpos hone (d-1) k w hw hw1 t hk ht
  rw [hs,hs',hspike] at h
  refine ⟨μ,a,hn,hsum,hi,?_⟩
  have hkm : (k:ℝ)/((n+1:ℕ):ℝ) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hm' : 2*(k:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast hm
    linarith
  have hpenalty : (Fintype.card I : ℝ) * ((2*r).choose d : ℝ) * L^(d+1) ≤ 1/4 := by
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (binomial_half r d hd L hpos hone hh) (by positivity)).trans
    rw [div_pow, one_pow, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity)]
    have hN' : (4:ℝ) * (Fintype.card I : ℝ) ≤ 2^d := by exact_mod_cast hN
    linarith
  linarith only [hkm,hpenalty,h]

end Leaderboard
#print axioms Leaderboard.per_user_quarter
