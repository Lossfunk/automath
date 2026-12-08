import Phase

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

inductive DemandRun (k : ℕ) : Finset ℕ → List ℕ → Finset ℕ → ℕ → Prop where
  | nil {H} (hcap : H.card≤k) : DemandRun k H [] H 0
  | cons {S T U a xs c}
      (hcap : S.card≤k) (hno : T⊆insert a S)
      (hlook : DemandRun k T xs U c) :
      DemandRun k S (a::xs) U (c+(if a∈S then 0 else 1))

lemma run_initial_cap {k : ℕ} {S U : Finset ℕ} {xs : List ℕ} {c : ℕ} (h : DemandRun k S xs U c) :
    S.card≤k := by cases h <;> assumption

lemma run_concat {k : ℕ} {S T U : Finset ℕ} {xs ys : List ℕ} {c d : ℕ}
    (h1 : DemandRun k S xs T c) (h2 : DemandRun k T ys U d) :
    DemandRun k S (xs++ys) U (c+d) := by
  induction h1 with
  | nil h => simpa using h2
  | @cons S T W a xs costs hs hn ht ih =>
    simp only [List.cons_append]
    have he := @DemandRun.cons k S T U a (xs++ys) (costs+d) hs hn (ih h2)
    convert he using 1 <;> omega

theorem seen_misses {k : ℕ} {S U : Finset ℕ} {xs : List ℕ} {c : ℕ}
    (h : DemandRun k S xs U c) :
    ∃ F : Finset ℕ, F.card≤c ∧ xs.toFinset∪U⊆S∪F := by
  induction h with
  | @nil H h =>
    refine ⟨∅,by simp,?_⟩
    simp
  | @cons S T U a xs c hcap hno hr ih =>
    obtain ⟨F,hF,hSF⟩ := ih
    have htail : xs.toFinset∪U⊆(insert a S)∪F := hSF.trans (union_subset_union hno (fun _ hi => hi))
    have hfull : (a::xs).toFinset∪U⊆(insert a S)∪F := by
      intro i hi
      simp only [List.toFinset_cons,mem_union,mem_insert] at hi
      rcases hi with (rfl|hi)|hi
      · exact mem_union.mpr (Or.inl (mem_insert_self _ _))
      · exact htail (mem_union.mpr (Or.inl hi))
      · exact htail (mem_union.mpr (Or.inr hi))
    by_cases ha : a∈S
    · rw [insert_eq_of_mem ha] at hfull
      exact ⟨F,by simpa [ha] using hF,hfull⟩
    · refine ⟨insert a F, ?_, ?_⟩
      · rw [if_neg ha]
        exact (card_insert_le _ _).trans (by omega)
      · exact hfull.trans (by
          intro q hq
          simp only [mem_union,mem_insert] at hq ⊢
          tauto)

theorem distinct_bound {k : ℕ} {S U : Finset ℕ} {xs : List ℕ} {c : ℕ}
    (h : DemandRun k S xs U c) : xs.toFinset.card≤k+c := by
  obtain ⟨F,hF,hh⟩ := seen_misses h
  have hsub : xs.toFinset⊆S∪F := (subset_union_left).trans hh
  exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add (run_initial_cap h) hF))

theorem adjacent_clean_charge {k c a b : ℕ} {S T U : Finset ℕ} {xs ys : List ℕ}
    (h1 : DemandRun k S xs T a) (h2 : DemandRun k T ys U b)
    (hfull : xs.toFinset.card=k) (hnew : (ys.toFinset\xs.toFinset).card=c) :
    c≤a+b := by
  have he := distinct_bound (run_concat h1 h2)
  rw [List.toFinset_append, union_comm] at he
  have hf := card_sdiff_add_card_inter ys.toFinset xs.toFinset
  have hu := card_union_add_card_inter ys.toFinset xs.toFinset
  omega

theorem sum_overlap_charge (n : ℕ) (a c : ℕ → ℕ)
    (h : ∀ i<n,c i≤a i+a (i+1)) :
    (∑ i ∈ range n, c i)≤2*(∑ i ∈ range (n+1), a i) := by
  calc
    _ ≤ ∑ i ∈ range n, (a i+a (i+1)) := by
      apply sum_le_sum
      intro i hi
      exact h i (mem_range.mp hi)
    _ ≤ _ := by
      rw [sum_add_distrib,two_mul]
      apply Nat.add_le_add
      · rw [sum_range_succ]
        exact Nat.le_add_right _ _
      · rw [sum_range_succ']
        exact Nat.le_add_right _ _

theorem global_upper (n k : ℕ) (a c : ℕ → ℕ) (C : ℕ → ℝ) (K : ℝ)
    (hK : 0≤K) (hpair : ∀ i<n,c i≤a i+a (i+1))
    (hcost : ∀ i<n, C i≤K*(c i:ℝ)) :
    (2*k:ℕ)+(∑ i ∈ range n,C i) ≤ (2*k:ℕ)+2*K*(∑ i ∈ range (n+1), (a i:ℝ)) := by
  have h := sum_overlap_charge n a c hpair
  have h' : (∑ i ∈ range n, (c i:ℝ))≤2*(∑ i ∈ range (n+1), (a i:ℝ)) := by exact_mod_cast h
  have hs : (∑ i ∈ range n, C i)≤K*(∑ i ∈ range n, (c i:ℝ)) := by
    rw [mul_sum]
    exact sum_le_sum (fun i hi=>hcost i (mem_range.mp hi))
  have hs2 := mul_le_mul_of_nonneg_left h' hK
  linarith

#print axioms adjacent_clean_charge
#print axioms global_upper
end AutoMath.PassivePaging

