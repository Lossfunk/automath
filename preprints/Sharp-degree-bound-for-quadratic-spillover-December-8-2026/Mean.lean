import Lower

open scoped BigOperators
open Finset
set_option linter.unusedSectionVars false

noncomputable section

namespace Spillover
variable {V : Type*} [Fintype V] [DecidableEq V]

def affine (a : ℝ) (w : V → ℝ) (x : Cube V) : ℝ :=
  a + ∑ v, w v * sign (x v)

def affineSquareCoeff (a : ℝ) (w : V → ℝ) (A : Finset V) : ℝ :=
  (if A = ∅ then a^2 + ∑ v, (w v)^2 else 0) +
  (if A.card = 1 then 2*a*(∏ v ∈ A, w v) else 0) +
  (if A.card = 2 then 2*(∏ v ∈ A, w v) else 0)

theorem affine_square_rep (a : ℝ) (w : V → ℝ) (x : Cube V) :
    affine a w x ^2 = ∑ A, affineSquareCoeff a w A * chi A x := by
  classical
  have hsq := star_square (univ : Finset V) (fun j => w j * sign (x j))
  simp only [mul_pow, sign_sq, mul_one, prod_mul_distrib] at hsq
  have h1 :
      (∑ A : Finset V, (if A.card = 1 then 2*a*(∏ v ∈ A, w v) else 0) * chi A x) =
          2*a*∑ v, w v * sign (x v) := by
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    have he : (univ : Finset (Finset V)).filter (fun A => A.card = 1) =
        (univ : Finset V).powersetCard 1 := by ext A; simp [mem_powersetCard]
    rw [he, powersetCard_one, sum_map, mul_sum]
    apply sum_congr rfl
    intro i _
    simp [chi,mul_assoc]
  have h2 :
      (∑ A : Finset V, (if A.card = 2 then 2*(∏ v ∈ A, w v) else 0) * chi A x) =
          2 * ∑ A ∈ (univ : Finset V).powersetCard 2, (∏ v ∈ A,w v)*chi A x := by
    simp_rw [ite_mul, zero_mul]
    rw [← sum_filter]
    have he : (univ : Finset (Finset V)).filter (fun A => A.card = 2) =
        (univ : Finset V).powersetCard 2 := by ext A; simp [mem_powersetCard]
    rw [he,mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  have h0 :
      (∑ A : Finset V, (if A = ∅ then a^2 + ∑ v, (w v)^2 else 0) * chi A x) =
        a^2 + ∑ v, (w v)^2 := by
    rw [sum_eq_single ∅]
    · simp [chi]
    · intro A _ hA; simp [hA]
    · simp
  unfold affine affineSquareCoeff
  simp_rw [add_mul, sum_add_distrib]
  rw [h0,h1,h2]
  change (a + ∑ v, w v * sign (x v)) ^ 2 =
     a^2 + (∑ v, (w v)^2) + 2*a*(∑ v,w v*sign (x v)) +
       2 * ∑ A ∈ (univ : Finset V).powersetCard 2,
               (∏ v ∈ A, w v)*(∏ v ∈ A,sign (x v))
  nlinarith only [hsq]

theorem linear_mean_local (N : Finset V) (hN : 2 ≤ N.card) (a b : ℝ) (w : V → ℝ)
    (hw : ∀ i ∈ N, w i = b / (2*(N.card:ℝ))) :
    avg (fun x => (affine a w x)^2 * pairWeight N x) = b^2 := by
  classical
  rw [avg_mul_eq]
  simp_rw [coeff_rep _ (affine_square_rep a w), pairWeight_coeff, mul_ite, mul_zero]
  rw [← sum_filter]
  have he : (univ : Finset (Finset V)).filter (fun A => A ∈ N.powersetCard 2) =
      N.powersetCard 2 := by ext A; simp
  rw [he]
  have hh (A : Finset V) (hA : A ∈ N.powersetCard 2) :
      affineSquareCoeff a w A = 2*(b/(2*(N.card:ℝ)))^2 := by
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hA
    have hne : A ≠ ∅ := by intro h; simp [h] at hcard
    have hp : (∏ v ∈ A,w v) = (b/(2*(N.card:ℝ)))^2 := by
      rw [show (∏ v ∈ A,w v) = ∏ _v ∈ A,(b/(2*(N.card:ℝ))) by
        apply prod_congr rfl
        intro v hv
        exact hw v (hsub hv), prod_const, hcard]
    simp [affineSquareCoeff,hne,hcard,hp]
  have hs : (∑ A ∈ N.powersetCard 2, affineSquareCoeff a w A *
      (4*(N.card:ℝ)/((N.card:ℝ)-1))) =
      ∑ _A ∈ N.powersetCard 2, (2*(b/(2*(N.card:ℝ)))^2) *
      (4*(N.card:ℝ)/((N.card:ℝ)-1)) := by
    apply sum_congr rfl
    intro A hA
    rw [hh A hA]
  rw [hs,sum_const,nsmul_eq_mul,card_powersetCard,cast_choose_two]
  have hN' : (2:ℝ) ≤ (N.card:ℝ) := by exact_mod_cast hN
  have h0 : (N.card:ℝ) ≠ 0 := by linarith
  have h1 : (N.card:ℝ)-1 ≠ 0 := by linarith
  field_simp
  ring

theorem published_unbiased (N : V → Finset V) (hN : ∀ i, 2 ≤ (N i).card)
    (a beta : V → ℝ) (w : V → V → ℝ)
    (hw : ∀ i j, j ∈ N i → w i j = beta i / (2*((N i).card:ℝ))) :
    avg (publishedStatistic N (fun i => affine (a i) (w i))) =
      (1 / (Fintype.card V : ℝ)) * ∑ i, (beta i)^2 := by
  unfold publishedStatistic
  rw [avg_scale,avg_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  have he : (fun x => (affine (a i) (w i) x)^2 * publishedWeight (N i) x) =
      fun x => (affine (a i) (w i) x)^2 * pairWeight (N i) x := by
    funext x
    rw [fairWeight_eq _ (hN i)]
    rfl
  rw [he,linear_mean_local _ (hN i) _ _ _ (hw i)]

#print axioms Spillover.linear_mean_local
#print axioms Spillover.published_unbiased
end Spillover
