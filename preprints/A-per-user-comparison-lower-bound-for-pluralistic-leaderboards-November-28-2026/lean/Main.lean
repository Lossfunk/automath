import PanelBound

noncomputable section
open scoped BigOperators Polynomial
namespace Leaderboard
open QueryTree

variable {I Seed : Type*} [Fintype I] [DecidableEq I] [Fintype Seed] {n r : ℕ}
abbrev Committee (n : ℕ) := Finset (Fin (n+1))

def missing (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (a : Fin (n+1))
    (t : QueryTree (RankQuery I n) (Committee n)) :=
  eventMass (panelMass L μ (fun _ : I => a)) (fun v => a ∉ run (answer v) t)

def markedBlocking (L : ℝ) (μ : ℝ[X] →ₗ[ℝ] ℝ) (a : Fin (n+1)) (W : Committee n) :=
  eventMass (markedWeight L μ n a) (fun v => ∀ x ∈ W, markedScore v x < markedScore v a)

theorem marked_top_blocks (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (μ : ℝ[X] →ₗ[ℝ] ℝ)
    (hμ : ∀ k j, 0 ≤ rankWeight μ k j) (a : Fin (n+1)) (W : Committee n) (ha : a ∉ W) :
    L * rankWeight μ n n ≤ markedBlocking L μ a W := by
  apply (marked_top_mass_lower L hL h1 μ hμ n a).trans
  apply eventMass_mono _ (markedWeight_nonneg L hL h1 μ hμ n a)
  intro v hv x hx
  exact hv x (fun he => ha (he ▸ hx))

omit [DecidableEq I] in
theorem null_common_panel (L : ℝ) (a : I → Fin (n+1)) :
    panelMass L uniformWeight a = panelMass L uniformWeight (fun _ : I => (0 : Fin (n+1))) := by
  funext v
  unfold panelMass productWeight
  apply Finset.prod_congr rfl
  intro i _
  exact markedWeight_null_common L n (a i) 0 (v i)

theorem uniform_missing_sum (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1)
    (t : QueryTree (RankQuery I n) (Committee n)) (k : ℕ)
    (hk : ∀ v, (run (answer v) t).card ≤ k) :
    ((n+1 : ℕ) : ℝ) - (k:ℝ) ≤ ∑ a : Fin (n+1), missing L uniformWeight a t := by
  classical
  let u := panelMass L uniformWeight (fun _ : I => (0 : Fin (n+1)))
  let W (v : I → BallotData n) := run (answer v) t
  simp only [missing, null_common_panel, eventMass]
  rw [Finset.sum_comm]
  have hn := panel_total L uniformWeight_one (fun _ : I => (0 : Fin (n+1)))
  have hw (v : I → BallotData n) : 0 ≤ u v := panel_nonneg L hL h1 uniform_rank_nonneg _ _
  calc
    _ = ∑ v, u v * (((n+1 : ℕ) : ℝ) - (k:ℝ)) := by
      rw [← Finset.sum_mul, show (∑ v, u v) = 1 from hn, one_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro v _
      change _ ≤ ∑ a : Fin (n+1), if a ∉ W v then u v else 0
      rw [← Finset.sum_filter]
      have hW : Finset.univ.filter (fun a : Fin (n+1) => a ∉ W v) = (W v)ᶜ := by ext; simp
      rw [hW, Finset.sum_const, nsmul_eq_mul, Finset.card_compl, Fintype.card_fin,
        Nat.cast_sub (by simpa using Finset.card_le_univ (W v)), mul_comm _ (u v)]
      apply mul_le_mul_of_nonneg_left _ (hw v)
      have he : ((W v).card : ℝ) ≤ (k:ℝ) := by exact_mod_cast hk v
      linarith

theorem some_null_missing (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1)
    (w : Seed → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1)
    (t : Seed → QueryTree (RankQuery I n) (Committee n)) (k : ℕ)
    (hk : ∀ j v, (run (answer v) (t j)).card ≤ k) :
    ∃ a : Fin (n+1), 1 - (k:ℝ)/((n+1 : ℕ):ℝ) ≤ ∑ j, w j * missing L uniformWeight a (t j) := by
  classical
  let m : ℝ := ((n+1 : ℕ):ℝ)
  let g (a : Fin (n+1)) : ℝ := ∑ j, w j * missing L uniformWeight a (t j)
  have hm : 0 < m := by dsimp only [m]; positivity
  have hs : m - (k:ℝ) ≤ ∑ a, g a := by
    have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Seed)) =>
      mul_le_mul_of_nonneg_left (uniform_missing_sum L hL h1 (t j) k (hk j)) (hw j))
    rw [← Finset.sum_mul, hw1, one_mul] at h
    simp only [g, ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset (Fin (n+1))))]
    exact h
  have hav : 1 - (k:ℝ)/m = (m - (k:ℝ))/m := by field_simp
  change ∃ a, 1 - (k:ℝ)/m ≤ g a
  rw [hav]
  by_contra! h
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := Fin (n+1))) (fun a _ => h a)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hh
  change (∑ a, g a) < m * ((m - (k:ℝ))/m) at hh
  rw [mul_comm m, div_mul_cancel₀ _ hm.ne'] at hh
  exact (not_lt_of_ge hs) hh

/-- Finite-sample adaptive lower bound. The rows are independent draws from
one normalized, nonnegative law on strict ballots. Randomized protocols use
an arbitrary finite seed law; per-user caps hold on all protocol paths. -/
theorem per_user_blocking (L : ℝ) (hL : 0 ≤ L) (h1 : L ≤ 1) (s k : ℕ)
    (w : Seed → ℝ) (hw : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1)
    (t : Seed → QueryTree (RankQuery I n) (Committee n))
    (hk : ∀ j v, (run (answer v) (t j)).card ≤ k) (ht : ∀ j, capped (t j) r) :
    ∃ (μ : ℝ[X] →ₗ[ℝ] ℝ) (a : Fin (n+1)),
      (∀ v, 0 ≤ markedWeight L μ n a v) ∧
      (∑ v, markedWeight L μ n a v) = 1 ∧
      (∀ v : BallotData n, Function.Injective (markedScore v)) ∧
      1 - (k:ℝ)/((n+1 : ℕ):ℝ) - (Fintype.card I : ℝ) * ((2*r).choose (s+1) : ℝ) * L^(s+2) ≤
        ∑ j, w j * eventMass (panelMass L μ (fun _ : I => a)) (fun v =>
          let W := run (answer v) (t j)
          a ∉ W ∧ L / ((s:ℝ)+1)^2 ≤ markedBlocking L μ a W) := by
  classical
  obtain ⟨μ,hn,hnorm,hm,hspike⟩ := rank_hard_model s
  have hμ : μ 1 = 1 := by
    have h := hnorm 0
    simpa [rankWeight, bernsteinPolynomial] using h
  obtain ⟨a,ha⟩ := some_null_missing L hL h1 w hw hw1 t k hk
  refine ⟨μ,a,markedWeight_nonneg L hL h1 μ hn n a, markedWeight_total L μ hμ n a,
    markedScore_injective, ?_⟩
  have hb (W : Committee n) : (a ∉ W ∧ L / ((s:ℝ)+1)^2 ≤ markedBlocking L μ a W) ↔ a ∉ W := by
    refine ⟨And.left, fun h => ⟨h, ?_⟩⟩
    rw [div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_left (hspike n) hL).trans (marked_top_blocks L hL h1 μ hn a W h)
  simp only [hb]
  change _ ≤ ∑ j, w j * missing L μ a (t j)
  have h := Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset Seed)) =>
    mul_le_mul_of_nonneg_left (transcript_lower L hL h1 μ s hn hm (fun _ : I => a) (t j) (ht j)
      (fun W => a ∉ W)) (hw j))
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul] at h
  change (∑ j, w j * missing L uniformWeight a (t j)) ≤
    (∑ j, w j * missing L μ a (t j)) + _ at h
  linarith only [h,ha]

end Leaderboard
#print axioms Leaderboard.per_user_blocking
