import Global

open Finset
open scoped BigOperators
noncomputable section
namespace RankTransfer
variable {α : Type} [LinearOrder α]

lemma sizes_nonnegative_all {I : Finset α} (x : α→ℝ) (hx : ∀ i ∈ I, 0 ≤ x i) :
    ∀ r, 0≤listSizes I x r := by
  intro r
  by_cases h : r-1<I.card
  · let i : Fin I.card := ⟨r-1,h⟩
    have he : listSizes I x r=listSizes I x (i.val+1) := by
      unfold listSizes valueOf
      have hh : i.val+1-1=r-1 := by dsimp [i]
      rw [hh]
    rw [he,listSizes_eq rfl x i]
    exact hx _ (orderEmbOfFin_mem _ _ _)
  · unfold listSizes valueOf
    have hj : (ordered I).length ≤ r-1 := by simp [ordered]; omega
    simp [List.getElem?_eq_none_iff.mpr hj]

lemma sizes_anti_all {I : Finset α} (x : α→ℝ) (hx : ∀ i ∈ I, 0≤x i) (ha : Antitone x) :
    Antitone (listSizes I x) := by
  intro i j hij
  by_cases h : j-1<I.card
  · let r : Fin I.card := ⟨i-1,by omega⟩
    let s : Fin I.card := ⟨j-1,h⟩
    have he (k : ℕ) (u : Fin I.card) (hu : u.val=k-1) :
        listSizes I x k=listSizes I x (u.val+1) := by
      unfold listSizes valueOf
      rw [show u.val+1-1=k-1 by omega]
    rw [he i r rfl,he j s rfl,listSizes_eq rfl x r,listSizes_eq rfl x s]
    exact ha ((I.orderEmbOfFin rfl).monotone (show r≤s from Nat.sub_le_sub_right hij 1))
  · have hh : (ordered I).length ≤ j-1 := by simp [ordered]; omega
    have hz : listSizes I x j=0 := by unfold listSizes valueOf; simp [List.getElem?_eq_none_iff.mpr hh]
    rw [hz]
    exact sizes_nonnegative_all x hx i

def predictedUniformCost (s I : Finset α) (x : α→ℝ) (a y : ℕ→ℝ) :=
  singletonTotal s x + orderedTotal (s\I) (fun i j => min (x i) (x j)) +
    blockCost I.card (s\I).card a y (listSizes (s\I) x)

lemma predicted_perfect_eq (s I : Finset α) (x : α→ℝ) (hx : ∀ i∈I, 0≤x i) (ha : Antitone x) :
    predictedUniformCost s I x (listSizes I x) (listSizes I x)=exactUniformCost s I x := by
  rw [exactUniformCost_expansion]
  unfold predictedUniformCost blockCost
  have hknown : knownCost I.card (listSizes I x) =
      (1/2)*orderedTotal I (fun i j => min (x i) (x j)) := by
    rw [← ordered_realize rfl x hx ha]
    unfold knownCost orderedMass
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [hknown]
  have hmix :
      (∑ j ∈ range (s\I).card, ∑ i ∈ range I.card,
        mixedExpected (listSizes I x (i+1)) (listSizes (s\I) x (j+1))
          (breakpoint I.card (listSizes I x) (i+1))) =
      ∑ j ∈ s\I, ∑ i ∈ range I.card,
        mixedExpected (listSizes I x (i+1)) (x j) (breakpoint I.card (listSizes I x) (i+1)) := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ∑ i ∈ range I.card,
        mixedExpected (listSizes I x (i+1)) (listSizes (s\I) x (j+1))
          (breakpoint I.card (listSizes I x) (i+1))) (s\I).card]
    simp_rw [listSizes_eq rfl x]
    exact index_sum (T := s\I) rfl (fun j => ∑ i ∈ range I.card,
      mixedExpected (listSizes I x (i+1)) (x j) (breakpoint I.card (listSizes I x) (i+1)))
  rw [hmix]
  ring

theorem smooth_consistent {s : Finset α} {n B : ℕ} (hs : s.card=n+2) (hB : B≤n)
    (x : α→ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) (ha : Antitone x)
    (a y : Finset α → ℕ→ℝ) (M : Finset α → ℝ)
    (hM : ∀ I ∈ s.powersetCard (B+1), 0≤M I)
    (hy : ∀ I ∈ s.powersetCard (B+1), ∀ i, 0≤y I i)
    (hyA : ∀ I ∈ s.powersetCard (B+1), Antitone (y I))
    (hh : ∀ I ∈ s.powersetCard (B+1), ∀ i : Fin I.card,
        (0 ≤ a I (i.val+1) ∧ a I (i.val+1) ≤ M I) ∧
        (0 ≤ y I (i.val+1) ∧ y I (i.val+1) ≤ M I) ∧ listSizes I x (i.val+1) ≤ M I)
    (hperm : ∀ I ∈ s.powersetCard (B+1), ∀ q,
      surv (fun i : Fin I.card => listSizes I x (i.val+1)) q =
      surv (fun i : Fin I.card => a I (i.val+1)) q) :
    (∑ I ∈ s.powersetCard (B+1), predictedUniformCost s I x (a I) (y I)) /
      ((n+2).choose (B+1):ℝ) ≤
      (2-((B+1:ℕ):ℝ)/((n+2:ℕ):ℝ))*benchmarkFull s x +
      20500*((n+2:ℕ):ℝ)*(∑ I ∈ s.powersetCard (B+1), absRank I.card (a I) (y I)) /
        ((n+2).choose (B+1):ℝ) := by
  have hp : 0 < ((s.powersetCard (B+1)).card) := by
    rw [card_powersetCard,hs]
    exact Nat.choose_pos (by omega)
  have hperf := perfect_uniform hs hB x hx ha
  have hperf' : (∑ I ∈ s.powersetCard (B+1), exactUniformCost s I x) /
      (((s.powersetCard (B+1)).card):ℝ) ≤
      (2-((B+1:ℕ):ℝ)/((n+2:ℕ):ℝ))*benchmarkFull s x := by
    rw [card_powersetCard,hs]
    exact hperf
  have hj := uniform_averaging (s.powersetCard (B+1))
    (fun I => predictedUniformCost s I x (a I) (y I))
    (exactUniformCost s · x) (fun I => absRank I.card (a I) (y I)) _
    (20500*((n+2:ℕ):ℝ)) hp hperf' (by
      intro I hI
      have hIx : ∀ i∈I, 0≤x i := fun i hi => hx i ((mem_powersetCard.mp hI).1 hi)
      have hb := sizes_nonnegative_all (I := s\I) x (fun i hi => hx i (sdiff_subset hi : i∈s))
      have ht := sizes_nonnegative_all x hIx
      have hcards : (((I.card:ℝ))+((s\I).card:ℝ))=((n+2:ℕ):ℝ) := by
        exact_mod_cast (by rw [card_sdiff ((mem_powersetCard.mp hI).1),hs]; have he := (mem_powersetCard.mp hI).2; omega :
          I.card+(s\I).card=n+2)
      have hdelta := pointwise_expected_delta (B := I.card) (U := (s\I).card)
        (a I) (y I) (fun _=>M I) (listSizes I x) (listSizes (s\I) x)
        (hy I hI) ht hb (hyA I hI) (sizes_anti_all x hIx ha)
        (fun i => (hh I hI i).2.1) (fun i => ⟨ht (i.val+1),(hh I hI i).2.2⟩)
        (fun i => (hh I hI i).1) (hM I hI) (hperm I hI)
      rw [hcards] at hdelta
      change predictedUniformCost s I x (a I) (y I) ≤
        exactUniformCost s I x + 20500*((n+2:ℕ):ℝ)*absRank I.card (a I) (y I)
      rw [← predicted_perfect_eq s I x hIx ha]
      unfold predictedUniformCost
      linarith)
  rwa [card_powersetCard,hs] at hj

#print axioms smooth_consistent
end RankTransfer
