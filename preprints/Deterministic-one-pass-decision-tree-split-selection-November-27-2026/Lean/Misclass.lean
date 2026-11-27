import Gini
namespace MergeableSplit
open Finset
open scoped BigOperators
variable {h : ℕ}
set_option maxHeartbeats 1400000

def miss (n s : ℝ) : ℝ := min s (n-s)
def twoMiss (m t n s : ℝ) : ℝ := miss n s + miss (m-n) (t-s)

theorem miss_delta (n s n' s' : ℝ) :
    |miss n s-miss n' s'|≤|n-n'|+|s-s'| := by
  have hA {a b c d δ : ℝ} (ha : a-c≤δ) (hb : b-d≤δ) : min a b-min c d≤δ := by
    have he : min a b≤min c d+δ := by
      rw [← min_add_add_right]
      apply min_le_min <;> linarith
    linarith
  have hb : |(n-s)-(n'-s')|≤|n-n'|+|s-s'| := by
    rw [show (n-s)-(n'-s')=(n-n')+(s'-s) by ring,abs_sub_comm s s']
    exact abs_add_le _ _
  have hd : |s-s'|≤|n-n'|+|s-s'| := by linarith [abs_nonneg (n-n')]
  apply abs_le.mpr
  constructor
  · have hu := hA ((abs_le.mp hd).1 |> fun hh => by linarith : s'-s≤|n-n'|+|s-s'|)
      ((abs_le.mp hb).1 |> fun hh => by linarith : (n'-s')-(n-s)≤|n-n'|+|s-s'|)
    unfold miss
    linarith
  · exact hA (le_trans (le_abs_self _) hd) (le_trans (le_abs_self _) hb)

theorem twoMiss_delta (m t n s n' s' : ℝ) :
    |twoMiss m t n s-twoMiss m t n' s'|≤2*(|n-n'|+|s-s'|) := by
  have h₁ := miss_delta n s n' s'
  have h₂ := miss_delta (m-n) (t-s) (m-n') (t-s')
  rw [show (m-n)-(m-n')=n'-n by ring,show (t-s)-(t-s')=s'-s by ring,
    abs_sub_comm n' n,abs_sub_comm s' s] at h₂
  unfold twoMiss
  rw [show ∀ a b c d : ℝ,a+b-(c+d)=(a-c)+(b-d) by intros; ring]
  exact (abs_add_le _ _).trans (by linarith only [h₁,h₂])

def integerMiss (n s : ℕ) : ℤ := min (s:ℤ) ((n:ℤ)-(s:ℤ))
def integerTwo (m t n s : ℕ) : ℤ := integerMiss n s + integerMiss (m-n) (t-s)

theorem integerMiss_cast (n s : ℕ) : (integerMiss n s:ℝ)=miss n s := by
  unfold integerMiss miss
  push_cast [Int.cast_min]
  rfl

theorem integerTwo_cast {m t n s : ℕ} (hn : n≤m) (hs : s≤t) :
    (integerTwo m t n s:ℝ)=twoMiss m t n s := by
  unfold integerTwo twoMiss
  rw [Int.cast_add,integerMiss_cast,integerMiss_cast,Nat.cast_sub hn,Nat.cast_sub hs]

def missQuery (c d : Sparse h) (j : ℕ) : ℤ :=
  integerTwo (sparseTotal c) (sparseTotal d) (sparseEst c j) (sparseEst d j)

def leastMiss (c d : Sparse h) (N : ℕ) : ℤ :=
  ((cuts c d N).image (missQuery c d)).min' ((cuts_nonempty c d N).image _)
def missCuts (c d : Sparse h) (N : ℕ) : Finset ℕ :=
  (cuts c d N).filter (fun j=>missQuery c d j=leastMiss c d N)

theorem missCuts_nonempty (c d : Sparse h) (N : ℕ) : (missCuts c d N).Nonempty := by
  have h := min'_mem ((cuts c d N).image (missQuery c d)) ((cuts_nonempty c d N).image _)
  obtain ⟨j,hj,hk⟩ := mem_image.mp h
  exact ⟨j,mem_filter.mpr ⟨hj,hk⟩⟩

def bestMiss (c d : Sparse h) (N : ℕ) : ℕ :=
  (missCuts c d N).min' (missCuts_nonempty c d N)
theorem bestMiss_valid (c d : Sparse h) (N : ℕ) : bestMiss c d N≤N :=
  cuts_in_range c d N _ (mem_filter.mp (min'_mem _ (missCuts_nonempty c d N))).1
theorem bestMiss_minimizes (c d : Sparse h) (N j : ℕ) (hj : j≤N) :
    missQuery c d (bestMiss c d N)≤missQuery c d j := by
  obtain ⟨k,hk,hc,hd⟩ := same_score_cut c d hj
  have h : missQuery c d k=missQuery c d j := by unfold missQuery; rw [hc,hd]
  have h' : missQuery c d (bestMiss c d N)=leastMiss c d N :=
    (mem_filter.mp (min'_mem _ (missCuts_nonempty c d N))).2
  rw [h',←h]
  exact min'_le _ _ (mem_image_of_mem _ hk)

noncomputable def majorityLoss {R : Type*} [Fintype R]
    (x : R→Fin (2^h)) (y : R→Fin 2) (j : ℕ) : ℝ :=
  twoMiss (Fintype.card R) (total (fun i=>(y i).val))
    (truePrefix x (fun _=>1) j) (truePrefix x (fun i=>(y i).val) j) / (Fintype.card R)

def Input.missThreshold (s : Input h 1) (K N : ℕ) :=
  bestMiss (s.countDigest K) (s.sumDigest K) N

theorem deterministic_misclassification (s : Input h 1) (K N : ℕ) (hK : 0<K)
    (hm : 0<Fintype.card s.records) (ε : ℝ) (hε : 8*(h:ℝ)≤ε*(K:ℝ)) :
    (s.countDigest K).support.card≤4*K+1 ∧ (s.sumDigest K).support.card≤4*K+1 ∧
    (cuts (s.countDigest K) (s.sumDigest K) N).card≤8*K+4 ∧
    s.missThreshold K N≤N ∧
    ∀ j≤N, majorityLoss s.coord s.label (s.missThreshold K N)≤
      majorityLoss s.coord s.label j+ε := by
  let c := s.countDigest K
  let d := s.sumDigest K
  let m := Fintype.card s.records
  let t := total (fun i=>(s.label i).val)
  let k := bestMiss c d N
  let n := fun j=>truePrefix s.coord (fun _=>1) j
  let z := fun j=>truePrefix s.coord (fun i=>(s.label i).val) j
  let nh := fun j=>sparseEst c j
  let zh := fun j=>sparseEst d j
  have hc : holds K s.coord (fun _=>1) c := s.build_holds K (fun _=>1)
  have hd : holds K s.coord (fun i=>(s.label i).val) d := s.build_holds K (fun y=>y.val)
  have hcS : c.support.card≤4*K+1 := s.build_space K (fun _=>1)
  have hdS : d.support.card≤4*K+1 := s.build_space K (fun y=>y.val)
  have ct : sparseTotal c=m := (total_holds hc).trans (total_ones _)
  have dt : sparseTotal d=t := total_holds hd
  have le_t : t≤m := by
    have h := total_labels_le s
    simpa [m,t] using h
  have hQ (j : ℕ) : (missQuery c d j:ℝ)=twoMiss m t (nh j) (zh j) := by
    unfold missQuery
    rw [ct,dt]
    exact integerTwo_cast (by simpa only [ct] using estimate_le_total c j)
      (by simpa only [dt] using estimate_le_total d j)
  have hk := bestMiss_valid c d N
  have hC : (cuts c d N).card≤8*K+4 := by have := cuts_card c d N; omega
  refine ⟨hcS,hdS,hC,hk,?_⟩
  intro j hj
  have hhk : (0:ℝ)<K := by exact_mod_cast hK
  have hhm : (0:ℝ)<m := by exact_mod_cast hm
  have ht : (t:ℝ)≤(m:ℝ) := by exact_mod_cast le_t
  have he (u : ℕ) :
      |twoMiss m t (n u) (z u)-twoMiss m t (nh u) (zh u)|
      ≤4*((h:ℝ)*(m:ℝ)/(K:ℝ)) := by
    have hn := real_est_error hK hc u
    rw [total_ones] at hn
    have hz := real_est_error hK hd u
    have ht' : (h:ℝ)*(t:ℝ)/(K:ℝ)≤(h:ℝ)*(m:ℝ)/(K:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) hhk.le
    have hne : |(n u:ℝ)-(nh u:ℝ)|≤(h:ℝ)*(m:ℝ)/(K:ℝ) := hn
    have hze : |(z u:ℝ)-(zh u:ℝ)|≤(h:ℝ)*(t:ℝ)/(K:ℝ) := hz
    exact (twoMiss_delta m t (n u) (z u) (nh u) (zh u)).trans (by linarith)
  have hmin : twoMiss m t (nh k) (zh k)≤twoMiss m t (nh j) (zh j) := by
    rw [←hQ,←hQ]
    exact Int.cast_le.mpr (bestMiss_minimizes c d N j hj)
  have hdiff : twoMiss m t (n k) (z k)-twoMiss m t (n j) (z j)
      ≤8*((h:ℝ)*(m:ℝ)/(K:ℝ)) := by
    linarith only [(abs_le.mp (he k)).2,(abs_le.mp (he j)).1,hmin]
  have hmε : 8*((h:ℝ)*(m:ℝ)/(K:ℝ))/(m:ℝ)≤ε := by
    calc
      _ = 8*(h:ℝ)/(K:ℝ) := by field_simp [hhm.ne',hhk.ne']; ring
      _ ≤ _ := (div_le_iff₀ hhk).mpr hε
  have hr := (div_le_div_of_nonneg_right hdiff hhm.le).trans hmε
  change twoMiss m t (n k) (z k)/(m:ℝ)≤twoMiss m t (n j) (z j)/(m:ℝ)+ε
  rw [sub_div] at hr
  linarith only [hr]

#print axioms deterministic_misclassification
end MergeableSplit
