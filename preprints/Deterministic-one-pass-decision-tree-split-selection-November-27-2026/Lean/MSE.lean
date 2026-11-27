import Query
namespace MergeableSplit
open Finset
open scoped BigOperators

variable {R : Type*}
noncomputable def sse (A : Finset R) (y : R→ℝ) : ℝ :=
  ∑ i∈A,(y i - (∑ j∈A,y j)/A.card)^2

theorem sse_formula (A : Finset R) (y : R→ℝ) :
    sse A y = (∑ i∈A,(y i)^2) - (∑ i∈A,y i)^2/A.card := by
  classical
  by_cases hA : A=∅
  · simp [hA,sse]
  let s : ℝ := ∑ i∈A,y i
  let n : ℝ := A.card
  have hn : n≠0 := by
    change (A.card:ℝ)≠0
    exact_mod_cast (fun hh=>hA (card_eq_zero.mp hh) : A.card≠0)
  change (∑ i∈A,(y i-s/n)^2) = (∑ i∈A,(y i)^2) - s^2/n
  have he (z : ℝ) : (z-s/n)^2 = z^2 - (2*(s/n))*z + (s/n)^2 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,nsmul_eq_mul]
  change (∑ i∈A,y i^2) - (2*(s/n))*s + n*(s/n)^2 =
    (∑ i∈A,y i^2) - s^2/n
  field_simp
  <;> ring

theorem sum_nonneg_bound (M : ℝ) (A : Finset R) (y : R→ℝ)
    (hy : ∀ i, 0≤y i ∧ y i≤M) :
    0≤∑ i∈A,y i ∧ (∑ i∈A,y i)≤M*(A.card:ℝ) := by
  refine ⟨Finset.sum_nonneg (fun i _=>(hy i).1),?_⟩
  calc
    _ ≤ ∑ _i∈A,M := Finset.sum_le_sum (fun i _=>(hy i).2)
    _ = _ := by simp [mul_comm,nsmul_eq_mul]

theorem sse_score (M : ℝ) (hM : 0≤M) (A : Finset R) (y : R→ℝ)
    (hy : ∀ i,0≤y i ∧ y i≤M) :
    sse A y = (∑ i∈A,y i^2)-score M A.card (∑ i∈A,y i) := by
  have hh := sum_nonneg_bound M A y hy
  rw [feasible_score hM (by positivity) hh.1 hh.2,sse_formula]

variable {h : ℕ} [Fintype R]
def leftRecords (x : R→Fin (2^h)) (j : ℕ) : Finset R := univ.filter (fun i=>(x i).val<j)
def rightRecords (x : R→Fin (2^h)) (j : ℕ) : Finset R := univ.filter (fun i=>j≤(x i).val)
noncomputable def mse (x : R→Fin (2^h)) (y : R→ℝ) (j : ℕ) : ℝ :=
  (sse (leftRecords x j) y+sse (rightRecords x j) y)/(Fintype.card R)

theorem split_sum {A : Type*} [AddCommMonoid A] (x : R→Fin (2^h)) (j : ℕ) (f : R→A) :
    (∑ i∈leftRecords x j,f i)+(∑ i∈rightRecords x j,f i)=∑ i,f i := by
  simp only [leftRecords,rightRecords,Finset.sum_filter,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : (x i).val<j
  · simp [hh,not_le_of_gt hh]
  · simp [hh,le_of_not_gt hh]

theorem left_count (x : R→Fin (2^h)) (j : ℕ) :
    (leftRecords x j).card=truePrefix x (fun _=>1) j := by
  rw [Finset.card_eq_sum_ones,leftRecords,truePrefix,Finset.sum_filter]

theorem left_labels (x : R→Fin (2^h)) (y : R→ℕ) (j : ℕ) :
    (∑ i∈leftRecords x j,(y i:ℝ))=(truePrefix x y j:ℝ) := by
  simp only [leftRecords,truePrefix,Finset.sum_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hh : (x i).val<j <;> simp [hh]

theorem mse_is_complement (x : R→Fin (2^h)) (y : R→ℕ) (M : ℕ)
    (hy : ∀ i,y i≤M) (j : ℕ) :
    mse x (fun i=>(y i:ℝ)) j = ((∑ i,(y i:ℝ)^2) -
      twoScore M (Fintype.card R) (total y) (truePrefix x (fun _=>1) j)
        (truePrefix x y j))/(Fintype.card R) := by
  have hy' (i : R) : 0≤(y i:ℝ) ∧ (y i:ℝ)≤(M:ℝ) :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast hy i⟩
  unfold mse
  rw [sse_score M (Nat.cast_nonneg _) _ _ hy',sse_score M (Nat.cast_nonneg _) _ _ hy']
  have he₁ := split_sum x j (fun i=>(y i:ℝ)^2)
  have he₂ := split_sum x j (fun i=>(y i:ℝ))
  have he₃ := split_sum x j (fun _=>(1:ℝ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ] at he₃
  have he₄ : ((rightRecords x j).card:ℝ)=(Fintype.card R:ℝ)-(truePrefix x (fun _=>1) j:ℝ) := by
    rw [← left_count x j]
    linarith
  have he₅ : (∑ i∈rightRecords x j,(y i:ℝ))=(total y:ℝ)-(truePrefix x y j:ℝ) := by
    rw [← left_labels x y j,total,Nat.cast_sum]
    linarith
  rw [he₄,he₅,left_count,left_labels,twoScore]
  congr 1
  linarith

#print axioms mse_is_complement
end MergeableSplit
