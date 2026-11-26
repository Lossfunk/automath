import TwinRisk
import StrictTangent

open Matrix Finset
open scoped BigOperators Matrix
namespace FinalistSeparation
open RobustD
variable {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

lemma twin_unique_information (hk : 4≤dim I) (w : Bool) (q : Edge (Option I)→ℝ)
    (hq : ∀ e, 0≤q e) (hs : ∑ e,q e=1) (hpd : (FInfo w q).PosDef)
    (he : Real.log (FInfo w q).det =
      Real.log (FInfo (I:=I) w (fun e => qStar (dim I) e.1 e.2)).det) :
    FInfo w q = FInfo (I:=I) w (fun e => qStar (dim I) e.1 e.2) := by
  let p (e : Edge (Option I)) := qStar (dim I) e.1 e.2
  have hM : (FInfo w p).PosDef := by
    rw [FInfo,twin_fisher_info]
    exact twin_posdef _ _ (U_pos dim_pos) (V_nonneg hk)
  by_contra hn
  have H := strict_tangent hM hpd hn
  have hh : (((FInfo w p)⁻¹)*(FInfo w q)).trace ≤ dim I+1 := by
    have e0 : (((FInfo w p)⁻¹)*(FInfo w q)).trace =
         ∑ e, q e * (fisher w e * (((FInfo w p)⁻¹)*edgeAtom e).trace) := by
      have hh0 (K : Matrix (Option I) (Option I) ℝ) :
          (K*(FInfo w q)).trace =
          ∑ e, q e * (fisher w e * (K*edgeAtom e).trace) := by
        unfold FInfo info
        simp only [Matrix.mul_sum,Matrix.mul_smul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul,mul_assoc]
      exact hh0 _
    rw [e0]
    calc
      _ ≤ ∑ e, q e*(dim I+1) := by
        apply Finset.sum_le_sum
        intro e _
        rw [twin_sensitivity hk]
        have hgap : 0 ≤ (dim I+1)*(5*dim I-16)/(25*dim I) := by
          have hp : 0<dim I := dim_pos
          exact div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
        apply mul_le_mul_of_nonneg_left _ (hq e)
        split
        · linarith
        · split <;> linarith
      _ = _ := by rw [←Finset.sum_mul,hs,one_mul]
  have hd : (Fintype.card (Option I):ℝ)=dim I+1 := size_relation
  rw [hd] at H
  change Real.log (FInfo w q).det = Real.log (FInfo w p).det at he
  linarith

noncomputable def qForm (M : Matrix (Option I) (Option I) ℝ) (x : Option I→ℝ) :=
    star x ⬝ᵥ (M *ᵥ x)
noncomputable def bTester : Option I→ℝ := fun i => if i=none then 1 else 0

lemma cross_mass_matrix (w : Bool) (q : Edge (Option I)→ℝ)
    (hd : ∀ e, directEdge e = true → q e=0) :
    qForm (FInfo w q) (fun _=>1) + qForm (FInfo w q) bTester =
      (2/9)*(∑ e∈crossSet I,q e) := by
  unfold qForm FInfo crossSet
  rw [quad_info,quad_info,←Finset.sum_add_distrib,Finset.sum_filter,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  have h (x : Option I→ℝ) (p r : Option (Option I)) :
      star x ⬝ᵥ (edgeAtom (p,r) *ᵥ x) = (p.elim 0 x-r.elim 0 x)^2 := by
    rw [quad_atom]
    congr 1
    unfold dotProduct groundProfile
    simp_rw [sub_mul,Finset.sum_sub_distrib]
    have hh (a : Option (Option I)) :
        (∑ i : Option I, (if a=some i then (1:ℝ) else 0)*x i)=a.elim 0 x := by
      cases a <;> simp [ite_mul,eq_comm]
    rw [hh,hh]
  rcases e with ⟨a,b⟩
  rw [show _ = _ from h (fun _=>1) a b,show _ = _ from h bTester a b]
  rcases a with (_|(_|i)) <;> rcases b with (_|(_|j)) <;>
    cases w <;> norm_num [crossEdge,fisher,trial,strength,bTester]
  all_goals try rw [hd _ rfl]
  all_goals try simp only [Option.some_ne_none,if_false,or_true]
  all_goals (try ring) <;> simp

lemma exact_cross_mass (hk : 4≤dim I) (w : Bool)
    (q : Edge (Option I)→ℝ) (hq : ∀ e,0≤q e) (hs : ∑ e,q e=1)
    (hpd : (FInfo w q).PosDef)
    (he : Real.log (FInfo w q).det =
      Real.log (FInfo (I:=I) w (fun e => qStar (dim I) e.1 e.2)).det) :
    (∑ e∈crossSet I,q e)=18*dim I/den (dim I) := by
  have hh := cross_mass_matrix w q ((twin_max hk w q hq hs hpd).2 he)
  rw [twin_unique_information hk w q hq hs hpd he,
    cross_mass_matrix w (fun e => qStar (dim I) e.1 e.2) (fun _ => directStar_zero),
    crossStar_closed] at hh
  linarith

lemma exact_winners :
    (∀ a : Option (Option I), a≠none → strength true a < strength (I:=I) true none) ∧
    (∀ a : Option (Option I), a≠some none → strength false a < strength (I:=I) false (some none)) := by
  constructor <;> intro a ha <;> rcases a with (_|(_|i)) <;> norm_num [strength] at *

/-- The same design maximizes the full Fisher determinant in both worlds; every
maximizer omits the direct pair and IID use obeys the stated error bound. -/
theorem d_optimal_winner_gap (hk : 4≤dim I) :
    let p : Edge (Option I)→ℝ := fun e => qStar (dim I) e.1 e.2
    (∀ e, 0≤p e) ∧ (∑ e,p e=1) ∧
    (∀ a : Option (Option I), a≠none → strength true a < strength (I:=I) true none) ∧
    (∀ a : Option (Option I), a≠some none → strength false a < strength (I:=I) false (some none)) ∧
    (∀ w, (FInfo w p).PosDef ∧ ∀ q : Edge (Option I)→ℝ,
      (∀ e,0≤q e) → (∑ e,q e=1) → (FInfo w q).PosDef →
      Real.log (FInfo w q).det ≤ Real.log (FInfo w p).det ∧
      (Real.log (FInfo w q).det = Real.log (FInfo w p).det →
        (∀ e, directEdge e = true → q e=0) ∧ (∑ e∈crossSet I,q e)=18*dim I/den (dim I) ∧
        ∀ (N : ℕ) (g : (Fin N→Edge (Option I)×Bool)→ℝ), (∀ t,0≤g t ∧ g t≤1) →
          (1-18*dim I/den (dim I))^N/2 ≤ priorError (experiment q (trial true))
            (experiment q (trial false)) g)) ∧
    (∀ N, ∃ g : (Fin N→Bool)→ℝ, (∀ t, 0≤g t ∧ g t≤1) ∧
         priorError (bernMass (trial true ((none,some none):Edge (Option I))))
         (bernMass (trial false ((none,some none):Edge (Option I)))) g ≤ (4/5)^N/2) := by
  refine ⟨fun _ => qStar_nonneg _ hk _ _,qStar_sum hk,exact_winners.1,exact_winners.2,?_,direct_risk⟩
  intro w
  constructor
  · rw [FInfo,twin_fisher_info]
    exact twin_posdef _ _ (U_pos dim_pos) (V_nonneg hk)
  · intro q hq hs hpd
    obtain ⟨hm,he⟩ := twin_max hk w q hq hs hpd
    refine ⟨hm,fun h => ⟨he h,exact_cross_mass hk w q hq hs hpd h,?_⟩⟩
    intro N g hg
    have H := twin_iid_risk q N g hq hs (he h) hg
    rwa [exact_cross_mass hk w q hq hs hpd h] at H

#print axioms d_optimal_winner_gap
end FinalistSeparation
