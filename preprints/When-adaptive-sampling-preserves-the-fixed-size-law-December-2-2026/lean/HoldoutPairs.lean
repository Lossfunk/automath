import DrawProbability

namespace Stratified
variable {I X : Type*} [DecidableEq I] [DecidableEq X] [Fintype I]
open scoped BigOperators
def gap (S T : State I X) : State I X := fun i => S i \ T i
def merge (S T : State I X) : State I X := fun i => S i ∪ T i

def available (accept : State I X → State I X) (pop S : State I X) : State I X :=
  fun i => (pop i \ S i) ∩ accept S i

def projective (B : BasisScheme I X) (A : State I X → State I X) : Prop :=
  ∀ S T, inside S T → (inside (gap T S) (A S) ↔ inside (B.basis T) S)

def passedPairs (A : State I X → State I X) (pop : State I X) (r m : I→ℕ) :
    Finset (Σ _ : State I X, State I X) :=
  (samples pop r).sigma (fun S => samples (available A pop S) m)

def topPairs (B : BasisScheme I X) (pop : State I X) (r m d : I→ℕ) :
    Finset (Σ _ : State I X, State I X) :=
  (samples pop (r+m)).sigma (fun T => samples (gap T (B.basis T)) (r-d))

def toTop (B : BasisScheme I X) (q : Σ _ : State I X, State I X) :
    Σ _ : State I X, State I X :=
  let T := merge q.1 q.2
  ⟨T,gap q.1 (B.basis T)⟩

def toPassed (B : BasisScheme I X) (q : Σ _ : State I X, State I X) :
    Σ _ : State I X, State I X :=
  let S := merge (B.basis q.1) q.2
  ⟨S,gap q.1 S⟩

variable (B : BasisScheme I X) (A : State I X → State I X) (pop : State I X)
variable (p : projective B A) (r m d : I→ℕ)
variable (hd : ∀ T, sizes T=r+m → sizes (B.basis T)=d) (hle : ∀ i,d i ≤ r i)

include p in
theorem leftFacts (S H : State I X) (h : ⟨S,H⟩∈passedPairs A pop r m) :
    inside S (merge S H) ∧ (∀ i, Disjoint (S i) (H i)) ∧
    sizes S=r ∧ sizes H=m ∧ sizes (merge S H)=r+m ∧
    inside (merge S H) pop ∧ inside (B.basis (merge S H)) S := by
  have hq := Finset.mem_sigma.mp h
  obtain ⟨hsPop,hsSize⟩ := (mem_samples _ _ _).mp hq.1
  obtain ⟨hhPop,hhSize⟩ := (mem_samples _ _ _).mp hq.2
  have hs : inside S (merge S H) := fun i => Finset.subset_union_left
  have disj (i : I) : Disjoint (S i) (H i) := by
    apply Finset.disjoint_left.mpr
    intro x hxs hxh
    exact (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hhPop i hxh)).1).2 hxs
  have hsize : sizes (merge S H)=r+m := by
    funext i
    change (S i ∪ H i).card = r i + m i
    rw [Finset.card_union_of_disjoint (disj i)]
    exact congrArg₂ (·+·) (congrFun hsSize i) (congrFun hhSize i)
  have hp : inside (merge S H) pop :=
    fun i => Finset.union_subset (hsPop i) (fun _ hm => (Finset.mem_sdiff.mp (Finset.mem_inter.mp (hhPop i hm)).1).1)
  have hor := (p S (merge S H) hs).mp ?_
  · exact ⟨hs,disj,hsSize,hhSize,hsize,hp,hor⟩
  · intro i x hx
    change x ∈ (S i ∪ H i) \ S i at hx
    rw [Finset.union_sdiff_cancel_left (disj i)] at hx
    exact (Finset.mem_inter.mp (hhPop i hx)).2

include p hd in
theorem images_top (q : Σ _ : State I X, State I X) (hq : q∈passedPairs A pop r m) :
    toTop B q∈topPairs B pop r m d := by
  obtain ⟨S,H⟩ := q
  rcases leftFacts B A pop p r m S H hq with ⟨hst,_,hs,_,ht,hpop,hb⟩
  apply Finset.mem_sigma.mpr
  refine ⟨(mem_samples _ _ _).mpr ⟨hpop,ht⟩,(mem_samples _ _ _).mpr ⟨?_,?_⟩⟩
  · intro i
    exact Finset.sdiff_subset_sdiff (hst i) (Finset.Subset.rfl)
  · funext i
    change (S i \ B.basis (merge S H) i).card = r i - d i
    rw [Finset.card_sdiff (hb i),show (S i).card=r i from congrFun hs i,
      show (B.basis (merge S H) i).card=d i from congrFun (hd _ ht) i]

include hd hle in
theorem rightFacts (T L : State I X) (h : ⟨T,L⟩∈topPairs B pop r m d) :
    inside (merge (B.basis T) L) T ∧ (∀ i, Disjoint (B.basis T i) (L i)) ∧
    sizes T=r+m ∧ inside T pop ∧ sizes (merge (B.basis T) L)=r := by
  have hq := Finset.mem_sigma.mp h
  obtain ⟨hp,ht⟩ := (mem_samples _ _ _).mp hq.1
  obtain ⟨hl,hlc⟩ := (mem_samples _ _ _).mp hq.2
  have hB := hd T ht
  have hjoin : inside (merge (B.basis T) L) T := fun i =>
    Finset.union_subset (B.subset T i) (fun _ lm => (Finset.mem_sdiff.mp (hl i lm)).1)
  have disj (i : I) : Disjoint (B.basis T i) (L i) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact (Finset.mem_sdiff.mp (hl i hb)).2 ha
  refine ⟨hjoin,disj,ht,hp,?_⟩
  funext i
  change (B.basis T i ∪ L i).card = r i
  rw [Finset.card_union_of_disjoint (disj i),show (B.basis T i).card=d i from congrFun hB i,
    show (L i).card=r i-d i from congrFun hlc i]
  exact Nat.add_sub_of_le (hle i)

include p hd hle in
theorem images_passed (q : Σ _ : State I X, State I X) (hq : q∈topPairs B pop r m d) :
    toPassed B q∈passedPairs A pop r m := by
  obtain ⟨T,L⟩ := q
  let S := merge (B.basis T) L
  rcases rightFacts B pop r m d hd hle T L hq with ⟨hst,_,ht,hpop,hs⟩
  apply Finset.mem_sigma.mpr
  refine ⟨(mem_samples _ _ _).mpr ⟨inside_trans hst hpop,hs⟩,
    (mem_samples _ _ _).mpr ⟨?_,?_⟩⟩
  · have hb : inside (B.basis T) S := fun i => Finset.subset_union_left
    have he := (p S T hst).mpr hb
    intro i x hx
    obtain ⟨hT,hs'⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hpop i hT,hs'⟩,he i hx⟩
  · funext i
    change (T i \ S i).card = m i
    rw [Finset.card_sdiff (hst i),show (T i).card=r i+m i from congrFun ht i,
      show (S i).card=r i from congrFun hs i,Nat.add_sub_cancel_left]

include p hd hle in
theorem passed_top_count :
    (passedPairs A pop r m).card=(topPairs B pop r m d).card := by
  apply Finset.card_bij' (fun q _ => toTop B q) (fun q _ => toPassed B q)
    (images_top B A pop p r m d hd) (images_passed B A pop p r m d hd hle)
  · rintro ⟨S,H⟩ h
    rcases leftFacts B A pop p r m S H h with ⟨_,disj,_,_,_,_,hb⟩
    let T := merge S H
    have hS : merge (B.basis T) (gap S (B.basis T))=S :=
      funext (fun i=>Finset.union_sdiff_of_subset (hb i))
    change (⟨merge (B.basis T) (gap S (B.basis T)),gap T (merge (B.basis T) (gap S (B.basis T)))⟩ : Σ _ : State I X, State I X) = ⟨S,H⟩
    rw [hS]
    congr 1
    exact funext (fun i => Finset.union_sdiff_cancel_left (disj i))
  · rintro ⟨T,L⟩ h
    rcases rightFacts B pop r m d hd hle T L h with ⟨hst,disj,_,_,_⟩
    let S := merge (B.basis T) L
    have hT : merge S (gap T S)=T := funext (fun i=>Finset.union_sdiff_of_subset (hst i))
    change (⟨merge S (gap T S),gap S (B.basis (merge S (gap T S)))⟩ : Σ _ : State I X, State I X) = ⟨T,L⟩
    rw [hT]
    congr 1
    exact funext (fun i=>Finset.union_sdiff_cancel_left (disj i))

end Stratified
#print axioms Stratified.passed_top_count
