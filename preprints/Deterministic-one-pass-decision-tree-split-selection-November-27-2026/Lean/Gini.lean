import Events
namespace MergeableSplit
open Finset
open scoped BigOperators

variable {R : Type*}
noncomputable def weightedGini (A : Finset R) (y : R→Fin 2) : ℝ :=
  let p := (∑ i∈A,(y i).val : ℝ)/(A.card:ℝ)
  (A.card:ℝ)*(1-p^2-(1-p)^2)

theorem weightedGini_is_sse (A : Finset R) (y : R→Fin 2) :
    weightedGini A y=2*sse A (fun i=>((y i).val:ℝ)) := by
  classical
  rw [sse_formula]
  have he : (∑ i∈A,((y i).val:ℝ)^2)=∑ i∈A,((y i).val:ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    have : (y i).val=0 ∨ (y i).val=1 := by have := (y i).isLt; omega
    rcases this with h|h <;> norm_num [h]
  rw [he]
  by_cases hA : A=∅
  · simp [weightedGini,hA]
  have hn : (A.card:ℝ)≠0 := by exact_mod_cast (fun h=>hA (card_eq_zero.mp h) : A.card≠0)
  unfold weightedGini
  field_simp [hn]
  ring

variable [Fintype R] {h : ℕ}
noncomputable def giniLoss (x : R→Fin (2^h)) (y : R→Fin 2) (j : ℕ) : ℝ :=
  (weightedGini (leftRecords x j) y+weightedGini (rightRecords x j) y)/(Fintype.card R)

theorem giniLoss_is_mse (x : R→Fin (2^h)) (y : R→Fin 2) (j : ℕ) :
    giniLoss x y j=2*mse x (fun i=>((y i).val:ℝ)) j := by
  unfold giniLoss mse
  rw [weightedGini_is_sse,weightedGini_is_sse]
  ring

theorem deterministic_binary_gini (s : Input h 1) (K N : ℕ) (hK : 0<K)
    (hm : 0<Fintype.card s.records) (ε : ℝ)
    (hε : 24*(h:ℝ)≤ε*(K:ℝ)) :
    (s.countDigest K).support.card≤4*K+1 ∧ (s.sumDigest K).support.card≤4*K+1 ∧
    (cuts (s.countDigest K) (s.sumDigest K) N).card≤8*K+4 ∧
    s.threshold K N≤N ∧
    ∀ j≤N, giniLoss s.coord s.label (s.threshold K N)
      ≤ giniLoss s.coord s.label j+ε := by
  have hr : 12*((1:ℕ):ℝ)^2*(h:ℝ)≤(ε/2)*(K:ℝ) := by
    norm_num
    linarith only [hε]
  rcases deterministic_regression s K N hK hm (ε/2) hr with ⟨hc,hd,he,hk,hq⟩
  refine ⟨hc,hd,he,hk,?_⟩
  intro j hj
  rw [giniLoss_is_mse,giniLoss_is_mse]
  linarith only [hq j hj]

#print axioms deterministic_binary_gini
end MergeableSplit
