import TwinFinal
import Mathlib.Algebra.Order.Ring.Pow

open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem worlds_same_fisher (q : Edge (Option I)→ℝ) :
    FInfo true q = FInfo false q := by
  have h (e : Edge (Option I)) : fisher true e = fisher false e := by
    rcases e with ⟨(_|(_|i)),(_|(_|j))⟩ <;> norm_num [fisher,trial,strength]
  simp only [FInfo,h]

lemma cross_rate_range {k : ℝ} (hk : 4≤k) :
    0 ≤ 18*k/den k ∧ 18*k/den k ≤ 18/(5*k) ∧ 18*k/den k ≤ 1 := by
  have h0 : 0 < k := by linarith
  have hd := den_pos h0
  refine ⟨by positivity,?_,?_⟩
  · apply (div_le_div_iff₀ hd (by positivity)).mpr
    unfold den
    nlinarith [sq_nonneg k]
  · apply (div_le_iff₀ hd).mpr
    unfold den
    nlinarith [mul_nonneg (show 0≤k-1 by linarith) (show 0≤5*k-4 by linarith)]

theorem quarter_error_requires_linear {k : ℝ} (hk : 4≤k) (N : ℕ)
    {error : ℝ} (hl : (1-18*k/den k)^N/2≤error) (hu : error≤1/4) :
    5*k/36 ≤ (N:ℝ) := by
  obtain ⟨h0,hmid,h1⟩ := cross_rate_range hk
  have ha : -1≤1-18*k/den k := by linarith
  have H := one_add_mul_sub_le_pow ha N
  have hc : 1/2 ≤ (N:ℝ)*(18*k/den k) := by linarith
  have hn : (N:ℝ)*(18*k/den k) ≤ N*(18/(5*k)) :=
    mul_le_mul_of_nonneg_left hmid (by positivity)
  have h : 1/2 ≤ (N:ℝ)*(18/(5*k)) := hc.trans hn
  rw [←mul_div_assoc,le_div_iff₀ (show 0<5*k by positivity)] at h
  linarith

theorem direct_four_quarter :
    ∃ g : (Fin 4→Bool)→ℝ, (∀ t,0≤g t ∧ g t≤1) ∧
      priorError (bernMass (trial true ((none,some none):Edge (Option I))))
        (bernMass (trial false ((none,some none):Edge (Option I)))) g ≤ 1/4 := by
  obtain ⟨g,hg,he⟩ := direct_risk (I:=I) 4
  exact ⟨g,hg,he.trans (by norm_num)⟩

theorem direct_one_fifth :
    ∃ g : (Fin 1→Bool)→ℝ, (∀ t,0≤g t ∧ g t≤1) ∧
      priorError (bernMass (trial true ((none,some none):Edge (Option I))))
        (bernMass (trial false ((none,some none):Edge (Option I)))) g = 1/5 := by
  let g (t : Fin 1→Bool) : ℝ := if t 0 then 1 else 0
  refine ⟨g,fun t => by dsimp [g]; split <;> norm_num,?_⟩
  rw [(direct_trials (I:=I)).1,(direct_trials (I:=I)).2]
  unfold priorError iidMass
  simp_rw [Fin.prod_univ_one]
  let e : (Fin 1→Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have h (t : Fin 1→Bool) : e t=t 0 := rfl
  dsimp only [g]
  simp_rw [←h]
  rw [e.sum_comp (fun y : Bool => bernMass (4/5) y * (1-(if y then 1 else 0)) +
    bernMass (1/5) y * (if y then 1 else 0))]
  norm_num [Fintype.sum_bool,bernMass]

#print axioms worlds_same_fisher
#print axioms quarter_error_requires_linear
#print axioms direct_one_fifth
end FinalistSeparation

namespace FinalistSeparation
open Matrix Finset
open scoped BigOperators Matrix
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem at_quarter_error_separation (hk : 4 ≤ dim I)
    (w : Bool) (q : Edge (Option I)→ℝ) (hq : ∀ e,0≤q e) (hs : ∑ e,q e=1)
    (hpd : (FInfo w q).PosDef)
    (he : Real.log (FInfo w q).det =
      Real.log (FInfo (I:=I) w (fun e => qStar (dim I) e.1 e.2)).det)
    (N : ℕ) (g : (Fin N→Edge (Option I)×Bool)→ℝ) (hg : ∀ t,0≤g t ∧ g t≤1)
    (herror : priorError (experiment q (trial true)) (experiment q (trial false)) g≤1/4) :
    5*dim I/36 ≤ (N:ℝ) := by
  have hd := (twin_max hk w q hq hs hpd).2 he
  have H := twin_iid_risk q N g hq hs hd hg
  rw [exact_cross_mass hk w q hq hs hpd he] at H
  exact quarter_error_requires_linear hk N H herror

#print axioms at_quarter_error_separation
end FinalistSeparation
