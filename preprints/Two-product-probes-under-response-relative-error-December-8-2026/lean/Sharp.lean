import Finite
import Mathlib.LinearAlgebra.Dimension.Constructions

open scoped BigOperators
namespace RelativeProbe

variable {I : Type*} [Fintype I]

lemma trace_rank_one (a : ℝ) (u : V I) (hu : ‖u‖=1) :
    (∑ i, a*(u i)^2) = a := by
  rw [← Finset.mul_sum,← norm_sq_sum,hu]
  ring

def restrictions {m : ℕ} (x : Fin m → V I) : (I → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun w j := ∑ i, w i*x j i
  map_add' u v := by
    funext j
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' a u := by
    funext j
    simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

lemma missing_direction {m : ℕ} (hm : m < Fintype.card I) (x : Fin m → V I) :
    ∃ u : V I, ‖u‖=1 ∧ ∀ j, ∑ i, u i*x j i = 0 := by
  classical
  let L := restrictions x
  have hni : ¬ Function.Injective L := by
    intro hh
    have hf := LinearMap.finrank_le_finrank_of_injective hh
    simp only [Module.finrank_pi,Fintype.card_fin] at hf
    omega
  unfold Function.Injective at hni
  push_neg at hni
  obtain ⟨v,w,heq,hd⟩ := hni
  have hne : v-w≠0 := sub_ne_zero.mpr hd
  let z : V I := (WithLp.equiv 2 _).symm (v-w)
  have hz : z≠0 := by
    intro hh
    apply hne
    exact (WithLp.equiv 2 _).symm.injective hh
  let u := normalized z
  refine ⟨u,normalize_unit z hz,?_⟩
  intro j
  have he : L (v-w)=0 := by rw [map_sub,heq,sub_self]
  have he0 : ∑ i, (v-w) i*x j i=0 := congrFun he j
  change (∑ i, (‖z‖⁻¹ * (v-w) i)*x j i) = 0
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum,he0,mul_zero]

inductive Procedure (I : Type*) [Fintype I] : ℕ → Type _
  | stop {m : ℕ} : ℝ → Procedure I m
  | ask {m : ℕ} : V I → (V I → Procedure I m) → Procedure I (m+1)

def eval {m : ℕ} (R : V I → V I) : Procedure I m → ℝ
  | .stop z => z
  | .ask x f => eval R (f (R x))

def zeroPath {m : ℕ} : Procedure I m → Fin m → V I
  | .stop _ => fun _ => 0
  | .ask x f => Fin.cons x (zeroPath (f 0))

lemma eval_no_signal (a : ℝ) (u : V I) {m : ℕ} (s : Procedure I m)
    (h : ∀ j, ∑ i, u i*zeroPath s j i=0) :
    eval (applyRankOne a u) s = eval (fun _ => 0) s := by
  induction s with
  | stop => rfl
  | ask x f ih =>
    have hh : applyRankOne a u x = 0 := by
      unfold applyRankOne
      have he := h 0
      change (∑ i,u i*x i)=0 at he
      rw [he,mul_zero,zero_smul]
    simp only [eval,hh]
    apply ih 0
    intro j
    have hz := h j.succ
    change (∑ i,u i*zeroPath (f 0) j i)=0 at hz
    exact hz

theorem deterministic_barrier {m : ℕ} (hm : m < Fintype.card I) (s : Procedure I m) :
    ∃ u : V I, ‖u‖=1 ∧ ∃ a : ℝ, (a=1 ∨ a=2) ∧
      (3/20)*a < |eval (applyRankOne a u) s-a| := by
  obtain ⟨u,hu,hall⟩ := missing_direction hm (zeroPath s)
  refine ⟨u,hu,?_⟩
  let z := eval (fun _ => 0) s
  by_cases H : (3/20:ℝ) < |z-1|
  · refine ⟨1,Or.inl rfl,?_⟩
    rw [eval_no_signal 1 u s hall]
    linarith
  · have HH := (abs_le.mp (le_of_not_gt H)).2
    refine ⟨2,Or.inr rfl,?_⟩
    rw [eval_no_signal 2 u s hall]
    change (3/20:ℝ)*2 < |z-2|
    have hz : z-2 ≤ 0 := by linarith
    rw [abs_of_nonpos hz]
    linarith

noncomputable def columnEnergy (reply : I → V I) : ℝ :=
  Real.sqrt (∑ i, ‖reply i‖^2)

theorem coordinate_sweep [DecidableEq I] (a : ℝ) (ha : 0<a) (u : V I) (hu : ‖u‖=1)
    (reply : I → V I) (hreply : ∀ i, ‖reply i-applyRankOne a u (EuclideanSpace.single i 1)‖
      ≤ ‖applyRankOne a u (EuclideanSpace.single i 1)‖/64) :
    |columnEnergy reply-a| ≤ a/64 := by
  have hnorm : ∑ i, |u i|^2=1 := by
    simp only [sq_abs,← norm_sq_sum,hu,one_pow]
  have he (i : I) : ‖applyRankOne a u (EuclideanSpace.single i 1)‖ = a*|u i| := by
    rw [matrix_on_axis,norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos ha,hu,mul_one]
  have hb (i : I) : (63/64)*a*|u i| ≤ ‖reply i‖ ∧ ‖reply i‖ ≤ (65/64)*a*|u i| := by
    have hh := (abs_norm_sub_norm_le (reply i) _).trans (hreply i)
    rw [he] at hh
    obtain ⟨h1,h2⟩ := abs_le.mp hh
    constructor <;> linarith
  have hg : ((63/64)*a)^2 ≤ ∑ i, ‖reply i‖^2 := by
    calc
      _ = ∑ i, (((63/64)*a)*|u i|)^2 := by
        simp_rw [mul_pow,← Finset.mul_sum,hnorm,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (by positivity) (hb i).1 2
  have hG : (∑ i, ‖reply i‖^2) ≤ ((65/64)*a)^2 := by
    calc
      _ ≤ ∑ i, (((65/64)*a)*|u i|)^2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hb i).2 2
      _ = _ := by simp_rw [mul_pow,← Finset.mul_sum,hnorm,mul_one]
  have hs : columnEnergy reply ^2 = ∑ i, ‖reply i‖^2 := by
    unfold columnEnergy
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hn : 0≤columnEnergy reply := Real.sqrt_nonneg _
  have h1 : (63/64)*a ≤ columnEnergy reply := by
    have hg' := hg.trans_eq hs.symm
    nlinarith
  have h2 : columnEnergy reply ≤ (65/64)*a := by
    have hG' := hs.le.trans hG
    nlinarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

#print axioms deterministic_barrier
#print axioms coordinate_sweep
end RelativeProbe
