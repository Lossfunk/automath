import MethodParity

namespace HiddenAtom.Many
open scoped BigOperators
open Finset
noncomputable section

/-- Among rates with fixed sum, filling unit buckets one at a time maximizes
the sum of squares. The residual is in [0,1]; no floor API is needed. -/
theorem pack_squares {I : Type*} (S : Finset I) (r : I→ℝ)
    (h : ∀ i∈S, 0≤r i ∧ r i≤1) :
    ∃ j : ℕ, ∃ u : ℝ, 0≤u ∧ u≤1 ∧
      (∑ i∈S, r i)=(j:ℝ)+u ∧ (∑ i∈S, r i*r i)≤(j:ℝ)+u^2 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,zero_le_one,by simp,by simp⟩
  | @insert i S hni ih =>
    obtain ⟨j,u,hu,hu1,hj,hq⟩ := ih (fun k hk => h k (mem_insert_of_mem hk))
    have hi := h i (mem_insert_self _ _)
    rw [sum_insert hni,sum_insert hni,hj]
    by_cases hs : r i+u≤1
    · refine ⟨j,r i+u,add_nonneg hi.1 hu,hs,by ring,?_⟩
      nlinarith [mul_nonneg hi.1 hu]
    · have hp := mul_nonneg (sub_nonneg.mpr hi.2) (sub_nonneg.mpr hu1)
      refine ⟨j+1,r i+u-1,by linarith,by linarith,?_,?_⟩
      · push_cast; ring
      · push_cast; nlinarith

/-- A quadratic-minus-square-sum score restricted to the packed path.
The parameters assume the stationary point is x in the h-th unit interval. -/
def along (c a b l j u : ℝ) :=
  c*(j+u)^2+a*(j+u)+b-l*(j+u^2)

theorem along_cut (c a b l : ℝ) (j : ℝ) :
    along c a b l j 1 = along c a b l (j+1) 0 := by unfold along; ring

theorem along_center (c a b l h x u : ℝ)
    (stationary : a= -2*c*(h+x)+2*l*x) :
    along c a b l h u-along c a b l h x=(c-l)*(u-x)^2 := by
  rw [stationary]; unfold along; ring

theorem along_compare_in (c a b l h x j u v : ℝ)
    (stationary : a= -2*c*(h+x)+2*l*x) :
    along c a b l j u-along c a b l j v =
      (u-v)*(2*c*(j-h)+(c-l)*(u+v-2*x)) := by
  rw [stationary]; unfold along; ring

theorem along_compare_between (c a b l h x j k u : ℝ)
    (stationary : a= -2*c*(h+x)+2*l*x) :
    along c a b l j u-along c a b l k u =
      (j-k)*(c*(j+k-2*h)+2*c*(u-x)+l*(2*x-1)) := by
  rw [stationary]; unfold along; ring

theorem along_min (c a b l x : ℝ) (h j : ℕ) (u : ℝ)
    (hl : 0≤l) (hc : l≤c) (hx : 0≤x) (hx' : x≤1/2) (hu : 0≤u) (hu' : u≤1)
    (stationary : a= -2*c*((h:ℝ)+x)+2*l*x) :
    along c a b l h x ≤ along c a b l j u := by
  have hC : 0≤c := hl.trans hc
  have hCL : 0≤c-l := sub_nonneg.mpr hc
  have central (v : ℝ) : along c a b l h x ≤ along c a b l h v := by
    have eq := along_center c a b l h x v stationary
    have nn := mul_nonneg hCL (sq_nonneg (v-x))
    linarith
  rcases lt_trichotomy j h with hj|rfl|hj
  · have jd : (j:ℝ)≤h-1 := by
      have : (j:ℝ)+1≤h := by exact_mod_cast (show j+1≤h by omega)
      linarith
    have first : along c a b l j 1 ≤ along c a b l j u := by
      have ineq := along_compare_in c a b l h x j u 1 stationary
      have hprod : 2*c*((j:ℝ)-h)+(c-l)*(u+1-2*x)≤0 := by
        have a₁ := mul_nonpos_of_nonneg_of_nonpos hC (show (j:ℝ)-h+1≤0 by linarith)
        have a₂ := mul_nonneg hCL (show 0≤1-u+2*x by linarith)
        linarith
      have := mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu') hprod
      linarith
    have second : along c a b l (h-1:ℝ) 1 ≤ along c a b l j 1 := by
      have eq := along_compare_between c a b l h x j ((h:ℝ)-1) 1 stationary
      have hprod : c*((j:ℝ)+((h:ℝ)-1)-2*h)+2*c*(1-x)+l*(2*x-1)≤0 := by
        have a₁ := mul_nonpos_of_nonneg_of_nonpos hC (show (j:ℝ)-h+1≤0 by linarith)
        have a₂ := mul_nonneg hC hx
        have a₃ := mul_nonpos_of_nonneg_of_nonpos hl (show 2*x-1≤0 by linarith)
        linarith
      have := mul_nonneg_of_nonpos_of_nonpos (by linarith : (j:ℝ)-(h-1)≤0) hprod
      linarith
    have cont := along_cut c a b l ((h:ℝ)-1)
    rw [sub_add_cancel] at cont
    rw [cont] at second
    exact (central 0).trans (second.trans first)
  · exact central u
  · have jd : (h:ℝ)+1≤j := by exact_mod_cast (show h+1≤j by omega)
    have first : along c a b l j 0 ≤ along c a b l j u := by
      have ineq := along_compare_in c a b l h x j u 0 stationary
      have hprod : 0≤2*c*((j:ℝ)-h)+(c-l)*(u+0-2*x) := by
        have a₁ := mul_nonneg hC (show 0≤(j:ℝ)-h-1 by linarith)
        have a₂ := mul_nonneg hCL (show 0≤u+1-2*x by linarith)
        linarith
      have := mul_nonneg (by simpa using hu) hprod
      linarith
    have second : along c a b l ((h:ℝ)+1) 0 ≤ along c a b l j 0 := by
      have eq := along_compare_between c a b l h x j ((h:ℝ)+1) 0 stationary
      have hprod : 0≤c*((j:ℝ)+((h:ℝ)+1)-2*h)+2*c*(0-x)+l*(2*x-1) := by
        have a₁ := mul_nonneg hC (show 0≤(j:ℝ)-h-1 by linarith)
        have a₂ := mul_nonneg hC (show 0≤1-2*x by linarith)
        have a₃ := mul_nonneg hl hx
        linarith
      have := mul_nonneg (by linarith : 0≤(j:ℝ)-(h+1)) hprod
      linarith
    rw [←along_cut] at second
    exact (central 1).trans (second.trans first)

theorem packed_score_min {I : Type*} [Fintype I] (r : I→ℝ)
    (hr : ∀ i, 0≤r i ∧ r i≤1) (c a b l x : ℝ) (h : ℕ)
    (hl : 0≤l) (hc : l≤c) (hx : 0≤x) (hx' : x≤1/2)
    (st : a= -2*c*((h:ℝ)+x)+2*l*x) :
    along c a b l h x ≤ c*(subtotal r)^2+a*subtotal r+b-l*squares r := by
  obtain ⟨j,u,hu,hu1,hs,hq⟩ := pack_squares (univ : Finset I) r (fun i _ => hr i)
  change subtotal r = _ at hs
  change squares r ≤ _ at hq
  have hlq := mul_le_mul_of_nonneg_left hq hl
  have hm := along_min c a b l x h j u hl hc hx hx' hu hu1 st
  rw [hs]
  unfold along at hm ⊢
  linarith

#print axioms pack_squares
#print axioms packed_score_min
end
end HiddenAtom.Many
