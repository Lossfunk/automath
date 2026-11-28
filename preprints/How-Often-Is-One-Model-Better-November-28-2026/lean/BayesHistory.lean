import PredictiveLaw

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

variable {T Y : Type*} [Fintype T] [DecidableEq T]

def localLike (law : Bool → OutcomeLaw T) (i : T) (s : Bool) :
    PairHistory T → ℝ
  | [] => 1
  | (j,o)::h => if i=j then (law s).mass i o * localLike law i s h else localLike law i s h

omit [Fintype T] in
theorem localLike_nonneg (law : Bool → OutcomeLaw T) (i : T) (s : Bool) (h : PairHistory T) :
    0 ≤ localLike law i s h := by
  induction h with
  | nil => norm_num [localLike]
  | cons z h ih =>
    simp only [localLike]
    split_ifs
    · exact mul_nonneg ((law s).nonneg i z.2) ih
    · exact ih

def localWeight (law : Bool → OutcomeLaw T) (a : ℝ) (h : PairHistory T) (i : T) (s : Bool) : ℝ :=
  (if s then a else 1-a) * localLike law i s h

def denom (law : Bool → OutcomeLaw T) (a : ℝ) (h : PairHistory T) (i : T) :=
  ∑ s, localWeight law a h i s

omit [Fintype T] in
theorem denom_eq (law : Bool → OutcomeLaw T) (a : ℝ) (h : PairHistory T) (i : T) :
    denom law a h i = a*localLike law i true h+(1-a)*localLike law i false h := by
  simp [denom,Fintype.sum_bool,localWeight,add_comm]

def weightOf (law : Bool → OutcomeLaw T) (a : ℝ) (h : PairHistory T) (σ : T → Bool) :=
  ∏ i, localWeight law a h i (σ i)

def evidence (law : Bool → OutcomeLaw T) (a : ℝ) (h : PairHistory T) :=
  ∏ i, denom law a h i

theorem sum_weightOf (law : Bool → OutcomeLaw T) (a : ℝ) (h : PairHistory T) :
    (∑ σ, weightOf law a h σ) = evidence law a h :=
  (Fintype.prod_sum (localWeight law a h)).symm

def predict (law : Bool → OutcomeLaw T) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (h : PairHistory T) : OutcomeLaw T where
  mass i o :=
    let v := posterior a (localLike law i true h) (localLike law i false h)
    v*(law true).mass i o+(1-v)*(law false).mass i o
  nonneg i o := by
    have H := posterior_interval a _ _ ha hb
      (localLike_nonneg law i true h) (localLike_nonneg law i false h)
    exact add_nonneg (mul_nonneg H.1 ((law true).nonneg i o))
      (mul_nonneg (sub_nonneg.mpr H.2) ((law false).nonneg i o))
  total i := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,(law true).total,(law false).total]
    ring

theorem weight_cons (law : Bool → OutcomeLaw T) (a : ℝ) (h : PairHistory T)
    (i : T) (o : Outcome) (σ : T → Bool) :
    weightOf law a ((i,o)::h) σ = weightOf law a h σ * (law (σ i)).mass i o := by
  classical
  unfold weightOf
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have E : (∏ j ∈ Finset.univ.erase i, localWeight law a ((i,o)::h) j (σ j)) =
      ∏ j ∈ Finset.univ.erase i, localWeight law a h j (σ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [localWeight, localLike, (Finset.mem_erase.mp hj).1]
  rw [E]
  simp only [localWeight,localLike,if_pos rfl,if_true]
  ring

theorem posterior_cancel (a x y : ℝ) (ha : 0 < a) (hb : a < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (a*x+(1-a)*y)*posterior a x y = a*x := by
  unfold posterior
  by_cases h : x+y=0
  · have hx' : x=0 := by linarith
    have hy' : y=0 := by linarith
    simp [h,hx',hy']
  · rw [if_neg h]
    have H : 0 < a*x+(1-a)*y := by
      rcases hx.eq_or_lt with hh | hh
      · have hh' : 0 < y := by
          by_contra! hn
          exact h (by linarith)
        rw [← hh, mul_zero, zero_add]
        exact mul_pos (sub_pos.mpr hb) hh'
      · exact add_pos_of_pos_of_nonneg (mul_pos ha hh) (mul_nonneg (sub_nonneg.mpr hb.le) hy)
    field_simp [H.ne']

theorem evidence_cons (law : Bool → OutcomeLaw T) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (h : PairHistory T) (i : T) (o : Outcome) :
    evidence law a h * (predict law a ha hb h).mass i o = evidence law a ((i,o)::h) := by
  unfold evidence
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [mul_right_comm]
  congr 1
  · rw [denom_eq,denom_eq]
    simp only [localLike,if_pos rfl]
    let x := localLike law i true h
    let y := localLike law i false h
    let m := a*x+(1-a)*y
    let p := posterior a x y
    change m * (p*(law true).mass i o+(1-p)*(law false).mass i o) =
      a*((law true).mass i o*x)+(1-a)*((law false).mass i o*y)
    have H : m*p=a*x := posterior_cancel a x y ha hb (localLike_nonneg ..) (localLike_nonneg ..)
    have H' : m*(1-p)=(1-a)*y := by dsimp only [m] at *; nlinarith only [H]
    rw [mul_add,← mul_assoc m p,← mul_assoc m (1-p),H,H']
    ring
  · apply Finset.prod_congr rfl
    intro j hj
    simp [denom_eq,localLike,(Finset.mem_erase.mp hj).1]

def realized (law : Bool → OutcomeLaw T) (σ : T → Bool) : OutcomeLaw T where
  mass i o := (law (σ i)).mass i o
  nonneg i o := (law (σ i)).nonneg i o
  total i := (law (σ i)).total i

/-- Integrating over independent latent signs and running the actual i.i.d.
rows is exactly the history-dependent predictive-tree execution. -/
theorem latent_equals_predictive (law : Bool → OutcomeLaw T) (a : ℝ) (ha : 0 < a) (hb : a < 1)
    (t : PairTree T Y) (h : PairHistory T) (f : Y → ℝ) :
    (∑ σ, weightOf law a h σ * t.expect (realized law σ) f) =
      evidence law a h * t.pathExpect (predict law a ha hb) f h := by
  induction t generalizing h with
  | stop y =>
    simp only [PairTree.expect,PairTree.pathExpect,← Finset.sum_mul,sum_weightOf]
  | sample i next ih =>
    simp only [PairTree.expect,PairTree.pathExpect,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro o _
    have he (σ : T → Bool) :
        weightOf law a h σ * ((realized law σ).mass i o * (next o).expect (realized law σ) f) =
          weightOf law a ((i,o)::h) σ * (next o).expect (realized law σ) f := by
      rw [weight_cons, mul_assoc]
      rfl
    simp only [he,ih,evidence_cons,← mul_assoc]

end PairedDiscordance
#print axioms PairedDiscordance.latent_equals_predictive
