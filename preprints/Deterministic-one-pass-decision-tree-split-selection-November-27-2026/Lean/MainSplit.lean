import MSE
namespace MergeableSplit
open Finset
open scoped BigOperators

variable {R : Type*} [Fintype R] {h M : ℕ}

theorem truePrefix_le (x : R→Fin (2^h)) (w : R→ℕ) (j : ℕ) :
    truePrefix x w j≤total w := by
  unfold truePrefix total
  apply Finset.sum_le_sum
  intro i _
  split <;> simp

theorem real_est_error {K : ℕ} {x : R→Fin (2^h)} {w : R→ℕ} {c : Sparse h}
    (hK : 0<K) (H : holds K x w c) (j : ℕ) :
    |(truePrefix x w j:ℝ)-(sparseEst c j:ℝ)|≤(h:ℝ)*(total w:ℝ)/(K:ℝ) := by
  have H' := estimate_holds H j
  have hn : (sparseEst c j:ℝ)≤(truePrefix x w j:ℝ) := by exact_mod_cast H'.1
  have he : (K:ℝ)*((truePrefix x w j:ℝ)-(sparseEst c j:ℝ))≤(h:ℝ)*(total w:ℝ) := by
    rw [← Nat.cast_sub H'.1]
    exact_mod_cast H'.2
  rw [abs_of_nonneg (sub_nonneg.mpr hn)]
  apply (le_div_iff₀ (by exact_mod_cast hK : (0:ℝ)<K)).mpr
  simpa only [mul_comm (K:ℝ)] using he

def Input.countDigest (s : Input h M) (K : ℕ) := s.build K (fun _=>1)
def Input.sumDigest (s : Input h M) (K : ℕ) := s.build K (fun y=>y.val)
def Input.threshold (s : Input h M) (K N : ℕ) :=
  bestCut (s.countDigest K) (s.sumDigest K) M N

theorem total_ones (R : Type*) [Fintype R] : total (fun _ : R=>1)=Fintype.card R := by
  simp [total]

theorem total_labels_le (s : Input h M) : total (fun i=>(s.label i).val)≤M*Fintype.card s.records := by
  unfold total
  calc
    _ ≤ ∑ _i : s.records,M := Finset.sum_le_sum (fun i _=>by have := (s.label i).isLt; omega)
    _ = _ := by simp [Nat.mul_comm]

/-- Deterministic, fully mergeable additive-error regression split;
the projected count and first-moment digests are the only statistics kept. -/
theorem deterministic_regression (s : Input h M) (K N : ℕ) (hK : 0<K)
    (hm : 0<Fintype.card s.records) (ε : ℝ)
    (hε : 12*(M:ℝ)^2*(h:ℝ)≤ε*(K:ℝ)) :
    (s.countDigest K).support.card≤4*K+1 ∧ (s.sumDigest K).support.card≤4*K+1 ∧
    (cuts (s.countDigest K) (s.sumDigest K) N).card≤8*K+4 ∧
    s.threshold K N≤N ∧
    ∀ j≤N, mse s.coord (fun i=>((s.label i).val:ℝ)) (s.threshold K N)
      ≤ mse s.coord (fun i=>((s.label i).val:ℝ)) j + ε := by
  let c := s.countDigest K
  let d := s.sumDigest K
  let w := fun i : s.records=>(s.label i).val
  let m := Fintype.card s.records
  let T := total w
  let k := bestCut c d M N
  let n := fun j : ℕ => (truePrefix s.coord (fun _=>1) j:ℝ)
  let z := fun j : ℕ => (truePrefix s.coord w j:ℝ)
  let nh := fun j : ℕ => (sparseEst c j:ℝ)
  let zh := fun j : ℕ => (sparseEst d j:ℝ)
  have hc : holds K s.coord (fun _=>1) c := s.build_holds K (fun _=>1)
  have hd : holds K s.coord w d := s.build_holds K (fun y=>y.val)
  have hcS : c.support.card≤4*K+1 := s.build_space K (fun _=>1)
  have hdS : d.support.card≤4*K+1 := s.build_space K (fun y=>y.val)
  have hNc : sparseTotal c=m := (total_holds hc).trans (total_ones _)
  have hNd : sparseTotal d=T := total_holds hd
  have hhM : (0:ℝ)≤M := Nat.cast_nonneg _
  have hhm : (0:ℝ)<m := by exact_mod_cast hm
  have hhk : (0:ℝ)<K := by exact_mod_cast hK
  have hmT : (T:ℝ)≤(M:ℝ)*(m:ℝ) := by exact_mod_cast total_labels_le s
  have hN (j : ℕ) : 0≤n j ∧ n j≤(m:ℝ) := by
    refine ⟨by positivity,?_⟩
    have he := truePrefix_le s.coord (fun _=>1) j
    rw [total_ones] at he
    dsimp [n,m]
    exact_mod_cast he
  have hZ (j : ℕ) : 0≤z j ∧ z j≤(T:ℝ) :=
    ⟨by positivity,by dsimp [z,T]; exact_mod_cast truePrefix_le s.coord w j⟩
  have hnh (j : ℕ) : 0≤nh j ∧ nh j≤(m:ℝ) := by
    refine ⟨by positivity,?_⟩
    have he := estimate_le_total c j
    rw [hNc] at he
    dsimp [nh]
    exact_mod_cast he
  have hzh (j : ℕ) : 0≤zh j ∧ zh j≤(T:ℝ) := by
    refine ⟨by positivity,?_⟩
    have he := estimate_le_total d j
    rw [hNd] at he
    dsimp [zh]
    exact_mod_cast he
  have hE (j : ℕ) :
      |n j-nh j|≤(h:ℝ)*(m:ℝ)/(K:ℝ) ∧
      |z j-zh j|≤(h:ℝ)*(T:ℝ)/(K:ℝ) := by
    have ee := real_est_error hK hc j
    rw [total_ones] at ee
    exact ⟨ee,real_est_error hK hd j⟩
  have hQ (j : ℕ) : (queryScore c d M j:ℝ)=twoScore M m T (nh j) (zh j) := by
    unfold queryScore
    rw [hNc,hNd]
    have h1 : sparseEst c j≤m := by simpa only [hNc] using estimate_le_total c j
    have h2 : sparseEst d j≤T := by simpa only [hNd] using estimate_le_total d j
    exact ratTwo_cast h1 h2
  have hk_valid : k≤N := bestCut_valid c d M N
  have hhC : (cuts c d N).card≤8*K+4 := by have := cuts_card c d N; omega
  refine ⟨hcS,hdS,hhC,hk_valid,?_⟩
  intro j hj
  let Q := {u : ℕ // u≤N}
  have hmax (u : Q) : twoScore M m T (nh u.val) (zh u.val) ≤ twoScore M m T (nh k) (zh k) := by
    rw [←hQ,←hQ]
    exact Rat.cast_le.mpr (bestCut_maximizes c d M u.property)
  have hreg := approx_max_regret (M:ℝ) (m:ℝ) (T:ℝ)
    ((h:ℝ)*(m:ℝ)/(K:ℝ)) ((h:ℝ)*(T:ℝ)/(K:ℝ)) hhM hhm
    (fun u : Q=>n u.val) (fun u=>z u.val) (fun u=>nh u.val) (fun u=>zh u.val)
    (fun u=>hN u.val) (fun u=>hZ u.val) (fun u=>hnh u.val) (fun u=>hzh u.val)
    (fun u=>hE u.val) ⟨k,hk_valid⟩ hmax ⟨j,hj⟩
  have hy (i : s.records) : (s.label i).val≤M := by have := (s.label i).isLt; omega
  change mse s.coord (fun i=>(w i:ℝ)) k ≤ mse s.coord (fun i=>(w i:ℝ)) j+ ε
  have eh :
      mse s.coord (fun i=>(w i:ℝ)) k - mse s.coord (fun i=>(w i:ℝ)) j =
        (twoScore M m T (n j) (z j)-twoScore M m T (n k) (z k))/(m:ℝ) := by
    rw [mse_is_complement s.coord w M hy,mse_is_complement s.coord w M hy]
    unfold n z T m
    ring
  have hdS' : (h:ℝ)*(T:ℝ)/(K:ℝ)≤(h:ℝ)*((M:ℝ)*(m:ℝ))/(K:ℝ) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmT (Nat.cast_nonneg _)) hhk.le
  have hcoef : (8*(M:ℝ)*((h:ℝ)*(T:ℝ)/(K:ℝ))+4*(M:ℝ)^2*((h:ℝ)*(m:ℝ)/(K:ℝ)))/(m:ℝ)≤ε := by
    calc
      _ ≤ (8*(M:ℝ)*((h:ℝ)*((M:ℝ)*(m:ℝ))/(K:ℝ))+4*(M:ℝ)^2*((h:ℝ)*(m:ℝ)/(K:ℝ)))/(m:ℝ) :=
        div_le_div_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left hdS' (by positivity)) _) hhm.le
      _ = 12*(M:ℝ)^2*(h:ℝ)/(K:ℝ) := by field_simp [hhm.ne',hhk.ne']; ring
      _ ≤ _ := (div_le_iff₀ hhk).mpr hε
  have hh : mse s.coord (fun i=>(w i:ℝ)) k - mse s.coord (fun i=>(w i:ℝ)) j ≤ ε := by
    rw [eh]
    exact hreg.trans hcoef
  linarith only [hh]

#print axioms deterministic_regression
end MergeableSplit
