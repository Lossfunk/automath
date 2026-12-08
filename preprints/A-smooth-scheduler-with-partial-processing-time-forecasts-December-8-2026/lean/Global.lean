import IntegralBridge

open Set MeasureTheory Finset
open scoped Interval BigOperators
noncomputable section
namespace RankTransfer
variable {α : Type} [LinearOrder α]

lemma pointsum_J {ι : Type} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 1 J) :
    IntervalIntegrable (fun t => ∑ i ∈ s, f i t) volume 1 J := by
  have he : (∑ i ∈ s, f i) = fun t => ∑ i ∈ s, f i t := by
    funext t
    rw [Finset.sum_apply]
  rw [← he]
  exact IntervalIntegrable.sum s hf

lemma mixedForUnknown_int (I : Finset α) (x : α→ℝ) (j : α) :
    IntervalIntegrable (fun t => mixedForUnknown I x j t) volume 1 J := by
  unfold mixedForUnknown
  exact pointsum_J (range I.card) _ (fun _ _ => mixed_integrable _ _ _)

lemma perfectCost_int (s I : Finset α) (x : α → ℝ) :
    IntervalIntegrable (fun t => perfectCost s I x t) volume 1 J := by
  unfold perfectCost
  exact intervalIntegrable_const.add
    (pointsum_J (s\I) _ (fun j _ => mixedForUnknown_int I x j))

def exactUniformCost (s I : Finset α) (x : α→ℝ) :=
  50*(∫ X in (1:ℝ)..J, perfectCost s I x X)

lemma const_mean (C : ℝ) : (50*(∫ _ in (1:ℝ)..J, C)) = C := by
  rw [intervalIntegral.integral_const,J_sub_one,smul_eq_mul]
  ring

theorem perfect_uniform {s : Finset α} {n B : ℕ} (hs : s.card=n+2) (hB : B≤n)
    (x : α → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (ha : Antitone x) :
    (∑ I ∈ s.powersetCard (B+1), exactUniformCost s I x)/((n+2).choose (B+1):ℝ) ≤
      (2-((B+1:ℕ):ℝ)/((n+2:ℕ):ℝ))*benchmarkFull s x := by
  let Z : ℝ := ((n+2).choose (B+1):ℝ)
  let f : ℝ → ℝ := fun X => (∑ I ∈ s.powersetCard (B+1), perfectCost s I x X)/Z
  have hi : IntervalIntegrable f volume 1 J := by
    have h := pointsum_J (s.powersetCard (B+1)) _ (fun I _ => perfectCost_int s I x)
    unfold f
    simp only [div_eq_mul_inv]
    exact h.mul_const _
  have hup := uniform_integral_upper hi (fun X hX hX' => perfect_expected hs hB x hx ha hX hX')
  have he : 50*(∫ X in (1:ℝ)..J, f X) =
      (∑ I ∈ s.powersetCard (B+1), exactUniformCost s I x) / Z := by
    unfold f exactUniformCost
    rw [← mul_sum]
    simp only [div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const,
      intervalIntegral.integral_finset_sum (fun I _ => perfectCost_int s I x)]
    ring
  rw [he] at hup
  exact hup

theorem exactUniformCost_expansion (s I : Finset α) (x : α→ℝ) :
    exactUniformCost s I x =
      singletonTotal s x+(1/2)*orderedTotal I (fun i j => min (x i) (x j))+
      orderedTotal (s\I) (fun i j => min (x i) (x j))+
      ∑ j ∈ s\I, ∑ i ∈ range I.card,
        mixedExpected (listSizes I x (i+1)) (x j) (breakpoint I.card (listSizes I x) (i+1)) := by
  unfold exactUniformCost perfectCost
  rw [intervalIntegral.integral_add intervalIntegrable_const (pointsum_J (s\I) _ (fun j _ =>
    mixedForUnknown_int I x j)),mul_add,const_mean,intervalIntegral.integral_finset_sum
      (fun j _ => mixedForUnknown_int I x j),mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  unfold mixedForUnknown
  rw [intervalIntegral.integral_finset_sum (fun _ _ => mixed_integrable _ _ _),mul_sum]
  exact sum_congr rfl (fun _ _ => mixed_expectation_eq _ _ _)

#print axioms perfect_uniform
#print axioms exactUniformCost_expansion
end RankTransfer
