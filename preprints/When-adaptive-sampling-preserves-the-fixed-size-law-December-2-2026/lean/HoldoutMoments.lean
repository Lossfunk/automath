import HoldoutPairs

namespace Stratified
variable {I X : Type*} [DecidableEq I] [DecidableEq X] [Fintype I]
open scoped BigOperators
def binomialProbe (a m : I→ℕ) : ℕ := ∏ i, (a i).choose (m i)
def observed (A : State I X → State I X) (pop S : State I X) : I→ℕ :=
  sizes (available A pop S)
def profileMoment (N r m d : I→ℕ) : ℕ :=
  if ∀ i,d i≤r i then
    binomialProbe N (r+m) * binomialProbe (r+m-d) (r-d)
  else 0

theorem left_count (A : State I X → State I X) (pop : State I X) (r m : I→ℕ) :
    (passedPairs A pop r m).card =
      ∑ S ∈ samples pop r, binomialProbe (observed A pop S) m := by
  simp only [passedPairs,Finset.card_sigma,samples_count]
  rfl

theorem right_count (B : BasisScheme I X) (pop : State I X) (r m d : I→ℕ)
    (hd : ∀ T, sizes T=r+m → sizes (B.basis T)=d) :
    (topPairs B pop r m d).card = binomialProbe (sizes pop) (r+m) *
      binomialProbe (r+m-d) (r-d) := by
  rw [topPairs,Finset.card_sigma]
  calc
    _ = ∑ T ∈ samples pop (r+m), binomialProbe (r+m-d) (r-d) := by
      apply Finset.sum_congr rfl
      intro T hT
      have h := (mem_samples T pop _).mp hT |>.2
      have hc : sizes (gap T (B.basis T))=r+m-d := by
        funext i
        change (T i \ B.basis T i).card = ((r+m) i)-(d i)
        rw [Finset.card_sdiff (B.subset _ _),show (T i).card=(r+m) i from congrFun h i,
          show (B.basis T i).card=d i from congrFun (hd T h) i]
      rw [samples_count,binomialProbe,← hc]
      rfl
    _ = _ := by simp [samples_count,binomialProbe,sizes]

theorem impossible_left (B : BasisScheme I X) (A : State I X→State I X)
    (p : projective B A) (pop : State I X) (r m d : I→ℕ)
    (hd : ∀ T, sizes T=r+m → sizes (B.basis T)=d) (h : ¬∀ i,d i≤r i) :
    passedPairs A pop r m = ∅ := by
  refine Finset.eq_empty_iff_forall_not_mem.mpr ?_
  rintro ⟨S,H⟩ he
  rcases leftFacts B A pop p r m S H he with ⟨_,_,hs,_,ht,_,hb⟩
  apply h
  intro i
  have hh := Finset.card_le_card (hb i)
  rw [show (B.basis (merge S H) i).card=d i from congrFun (hd _ ht) i,
    show (S i).card=r i from congrFun hs i] at hh
  exact hh

theorem exact_binomial_moments (B : BasisScheme I X) (A : State I X→State I X)
    (p : projective B A) (pop : State I X) (r m d : I→ℕ)
    (hd : ∀ T, sizes T=r+m → sizes (B.basis T)=d) :
    (∑ S ∈ samples pop r, binomialProbe (observed A pop S) m) =
      profileMoment (sizes pop) r m d := by
  rw [← left_count]
  by_cases h : ∀ i,d i≤r i
  · rw [passed_top_count B A pop p r m d hd h,right_count B pop r m d hd,profileMoment,if_pos h]
  · rw [impossible_left B A p pop r m d hd h,Finset.card_empty,profileMoment,if_neg h]

end Stratified
#print axioms Stratified.exact_binomial_moments
