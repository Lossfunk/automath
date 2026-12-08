import Ratio
import Lower
import Mathlib.Algebra.Order.Floor.Ring

open scoped BigOperators
open Finset
namespace NoisyProduct

noncomputable def meshPoint (M : ℕ) (i : Fin (M+1)) : ℝ := (i.val:ℝ)/M

theorem mesh_nonneg (M : ℕ) (i : Fin (M+1)) : 0≤meshPoint M i := by
  unfold meshPoint; positivity

theorem mesh_le_one (M : ℕ) (hM : 0<M) (i : Fin (M+1)) : meshPoint M i ≤1 := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  rw [meshPoint,div_le_iff₀ hM',one_mul]
  exact_mod_cast Nat.le_of_lt_succ i.isLt

theorem mesh_approximates (M : ℕ) (hM : 0<M) (t : ℝ) (ht0 : 0≤t) (ht1 : t≤1) :
    ∃ i : Fin (M+1), |meshPoint M i - t| ≤ 1/(M:ℝ) := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  let k := ⌊t*(M:ℝ)⌋₊
  have hk1 : (k:ℝ)≤t*M := Nat.floor_le (by positivity)
  have hk2 : t*(M:ℝ)<(k:ℝ)+1 := Nat.lt_floor_add_one _
  have htM : t*(M:ℝ)≤M := by simpa using mul_le_mul_of_nonneg_right ht1 hM'.le
  have hkM : k ≤ M := by exact_mod_cast hk1.trans htM
  refine ⟨⟨k,Nat.lt_succ_of_le hkM⟩, ?_⟩
  change |(k:ℝ)/M-t| ≤ _
  have he : (k:ℝ)/M ≤ t := (div_le_iff₀ hM').mpr hk1
  rw [abs_of_nonpos (sub_nonpos.mpr he), neg_sub, sub_div' hM'.ne']
  rw [div_le_div_iff_of_pos_right hM']
  linarith

noncomputable def meshFactors {q M : ℕ} (v : Fin q → Fin (M+1)) : Fin q → Plane :=
  fun j => chart (meshPoint M (v j))

theorem centered_mesh {q M : ℕ} (hM : 0<M) (t : Fin q → ℝ)
    (ht0 : ∀ j, 0≤t j) (ht1 : ∀ j, t j≤1) :
    ∃ v : Fin q → Fin (M+1), ∀ j, defect (chart (t j)) (meshPoint M (v j)) ≤ 4/(M:ℝ)^2 := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  choose v hv using fun j => mesh_approximates M hM (t j) (ht0 j) (ht1 j)
  refine ⟨v, fun j => ?_⟩
  have he := (chart_two_sided (t j) (meshPoint M (v j)) (ht0 j) (ht1 j)
    (mesh_nonneg _ _) (mesh_le_one M hM _)).2.trans (mul_le_mul_of_nonneg_left (hv j) (by norm_num))
  have hsq := mul_le_mul he he (abs_nonneg _) (by positivity)
  unfold defect
  have hrev : wedge (chart (meshPoint M (v j))) (chart (t j)) =
      -wedge (chart (t j)) (chart (meshPoint M (v j))) := by unfold wedge; ring
  rw [hrev,neg_sq]
  calc
    _ ≤ (2*(1/(M:ℝ)))^2 := by simpa only [← pow_two, sq_abs] using hsq
    _ = _ := by ring

theorem mesh_overlap {q M k b : ℕ} (hb : 5≤b) (hM : 0<M) (hk : 8*k≤M^2)
    (hM8 : 8≤M^2) (hq : q≤(b-5)*k) (t : Fin q → ℝ)
    (ht0 : ∀ j, 0≤t j) (ht1 : ∀ j, t j≤1) :
    ∃ v : Fin q → Fin (M+1),
      32*precision b ≤ dotT (productVec (fun j => chart (t j))) (productVec (meshFactors v))^2 := by
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  let d : ℝ := 4/(M:ℝ)^2
  have hd0 : 0≤d := by unfold d; positivity
  have hd1 : d≤1 := by
    unfold d
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast ((by decide : 4≤8).trans hM8)
  have hdK : (k:ℝ)*d ≤ 1/2 := by
    unfold d
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have hk' : 8*(k:ℝ)≤(M:ℝ)^2 := by exact_mod_cast hk
    linarith
  have hhalf : (1/2:ℝ) ≤ (1-d)^k := by
    have hh := one_sub_sum_le_prod (Finset.univ : Finset (Fin k)) (fun _ => d)
      (fun _ => hd0) (fun _ => hd1)
    simp at hh
    linarith
  have hp : 32*precision b = (1/2:ℝ)^(b-5) := by
    have hs : b-5+5=b := Nat.sub_add_cancel hb
    unfold precision
    conv_lhs => rw [← hs, pow_add]
    norm_num <;> ring
  obtain ⟨v,hv⟩ := centered_mesh hM t ht0 ht1
  refine ⟨v,?_⟩
  rw [dot_productVec, ← Finset.prod_pow, hp]
  calc
    _ ≤ ((1-d)^k)^(b-5) := pow_le_pow_left₀ (by norm_num) hhalf _
    _ = (1-d)^((b-5)*k) := by rw [← pow_mul, Nat.mul_comm k]
    _ ≤ (1-d)^q := pow_le_pow_of_le_one (by linarith) (by linarith) hq
    _ = ∏ _j : Fin q, (1-d) := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod (fun _ _ => by linarith)
      intro j _
      have hp := ip_wedge (chart (t j)) (meshFactors v j) (unit_chart _) (unit_chart _)
      have hrev : wedge (chart (t j)) (meshFactors v j) = -wedge (meshFactors v j) (chart (t j)) := by
        unfold wedge; ring
      rw [hrev,neg_sq] at hp
      change ip (chart (t j)) (meshFactors v j) ^ 2 + defect (chart (t j)) (meshPoint M (v j)) = 1 at hp
      linarith [hv j]

theorem precision_upper {q M k b : ℕ} (hb : 5≤b) (hM : 0<M) (hk : 8*k≤M^2)
    (hM8 : 8≤M^2) (hq : q≤(b-5)*k) (t : Fin q → ℝ)
    (ht0 : ∀ j, 0≤t j) (ht1 : ∀ j, t j≤1) (a : ℝ) (ha : 0<a)
    (r : (Fin q → Fin (M+1)) → Tensor q)
    (hnoise : ∀ v, normSq (r v - spike a (fun j => chart (t j)) (productVec (meshFactors v)))
      ≤ (precision b*a)^2) :
    ∃ v : Fin q → Fin (M+1),
      (∀ w, dotT (productVec (meshFactors w)) (r w) ≤ dotT (productVec (meshFactors v)) (r v)) ∧
      |ratioEstimate (productVec (meshFactors v)) (r v) - a| ≤ a/4 := by
  classical
  let u := fun j => chart (t j)
  let rho := precision b
  have hr : 0<rho := by unfold rho precision; positivity
  have hr1 : rho≤1 := by unfold rho precision; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hn : (Finset.univ : Finset (Fin q → Fin (M+1))).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin q → Fin (M+1) => dotT (productVec (meshFactors v)) (r v)) hn
  refine ⟨v,fun w => hv w (Finset.mem_univ _),?_⟩
  obtain ⟨w,hw⟩ := mesh_overlap hb hM hk hM8 hq t ht0 ht1
  have hwd := noisy_score_error a rho ha hr.le u (productVec (meshFactors w)) (r w)
    (norm_productVec _ (fun _ => unit_chart _)) (hnoise w)
  change 32*rho ≤ dotT (productVec u) (productVec (meshFactors w))^2 at hw
  have hprod := mul_le_mul_of_nonneg_left hw ha.le
  have hs := (abs_le.mp hwd).1
  have hv' := hv w (Finset.mem_univ _)
  apply robust_ratio a rho ha hr hr1 u (fun _ => unit_chart _) _ _
    (norm_productVec _ (fun _ => unit_chart _)) (hnoise v)
  change 16*rho*a ≤ dotT (productVec (meshFactors v)) (r v)
  nlinarith [mul_nonneg hr.le ha.le]

theorem high_precision_one_query {q b : ℕ} (hb : 2*q+5≤b) (a : ℝ) (ha : 0<a)
    (t : Fin q → ℝ) (ht0 : ∀ j, 0≤t j) (ht1 : ∀ j,t j≤1) (y : Tensor q)
    (hnoise : normSq (y-spike a (fun j => chart (t j))
        (productVec (fun _j : Fin q => chart (1/2)))) ≤ (precision b*a)^2) :
    |ratioEstimate (productVec (fun _j : Fin q => chart (1/2))) y - a| ≤ a/4 := by
  let u := fun j => chart (t j)
  let x : Tensor q := productVec (fun _j : Fin q => chart (1/2))
  let rho := precision b
  have hr : 0<rho := by unfold rho precision; positivity
  have hr1 : rho≤1 := by unfold rho precision; exact pow_le_one₀ (by norm_num) (by norm_num)
  have hx : normSq x = 1 := norm_productVec _ (fun _ => unit_chart _)
  have hc : 32*rho ≤ dotT (productVec u) x ^ 2 := by
    have hb' : precision b ≤ precision (2*q+5) := by
      unfold precision
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hb
    calc
      _ ≤ 32*precision (2*q+5) := mul_le_mul_of_nonneg_left hb' (by norm_num)
      _ = (1/4:ℝ)^q := by unfold precision; rw [pow_add,pow_mul]; norm_num <;> ring
      _ = ∏ _j : Fin q, (1/4:ℝ) := by simp
      _ ≤ _ := by
        unfold x u
        rw [dot_productVec, ← Finset.prod_pow]
        apply Finset.prod_le_prod (fun _ _ => by norm_num)
        intro j _
        have h := local_midpoint_overlap (t j) (ht0 j) (ht1 j)
        nlinarith [mul_nonneg (sub_nonneg.mpr h) (show (0:ℝ) ≤ ip (chart (t j)) (chart (1/2)) from by linarith)]
  have he := (abs_le.mp (noisy_score_error a rho ha hr.le u x y hx hnoise)).1
  have hp := mul_le_mul_of_nonneg_left hc ha.le
  apply robust_ratio a rho ha hr hr1 u (fun _ => unit_chart _) x y hx hnoise
  nlinarith [mul_nonneg hr.le ha.le]

theorem coarse_precision_upper {q M b : ℕ} (hb : 3≤b) (hM : 0<M) (hq : 32*q≤M^2)
    (t : Fin q → ℝ) (ht0 : ∀ j, 0≤t j) (ht1 : ∀ j, t j≤1)
    (a : ℝ) (ha : 0<a) (r : (Fin q → Fin (M+1)) → Tensor q)
    (hnoise : ∀ v, normSq (r v-spike a (fun j => chart (t j)) (productVec (meshFactors v)))
      ≤ (precision b*a)^2) :
    ∃ v : Fin q → Fin (M+1),
      (∀ w, dotT (productVec (meshFactors w)) (r w) ≤ dotT (productVec (meshFactors v)) (r v)) ∧
      |dotT (productVec (meshFactors v)) (r v)-a| ≤ a/4 := by
  classical
  let u := fun j => chart (t j)
  let rho := precision b
  have hr : 0≤rho := by unfold rho precision; positivity
  have hrmax : rho≤1/8 := by
    unfold rho precision
    exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) hb).trans_eq (by norm_num : (1/2:ℝ)^3=1/8)
  obtain ⟨w,hw⟩ := centered_mesh hM t ht0 ht1
  have hM' : (0:ℝ)<M := by exact_mod_cast hM
  have hq' : 32*(q:ℝ)≤(M:ℝ)^2 := by exact_mod_cast hq
  let d : Fin q → ℝ := fun j => defect (chart (t j)) (meshPoint M (w j))
  have hdh : ∑ j,d j ≤ 1/8 := by
    calc
      _ ≤ ∑ _j : Fin q, 4/(M:ℝ)^2 := Finset.sum_le_sum fun j _ => hw j
      _ = (q:ℝ)*(4/(M:ℝ)^2) := by simp
      _ ≤ 1/8 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have hover : (7/8:ℝ)≤ dotT (productVec u) (productVec (meshFactors w))^2 := by
    rw [dot_productVec, ← Finset.prod_pow]
    have he (j : Fin q) : ip (u j) (meshFactors w j)^2 = 1-d j := by
      have hp := ip_wedge (u j) (meshFactors w j) (unit_chart _) (unit_chart _)
      have he : wedge (u j) (meshFactors w j) = -wedge (meshFactors w j) (u j) := by unfold wedge; ring
      rw [he, neg_sq] at hp
      change ip (u j) (meshFactors w j)^2 + d j = 1 at hp
      linarith
    simp only [he]
    have hp := one_sub_sum_le_prod Finset.univ d (fun j => sq_nonneg _) (fun j => defect_le_one _ (unit_chart _) _)
    linarith
  have hn : (Finset.univ : Finset (Fin q → Fin (M+1))).Nonempty :=
    ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨v,_,hv⟩ := Finset.exists_max_image Finset.univ
    (fun v : Fin q → Fin (M+1) => dotT (productVec (meshFactors v)) (r v)) hn
  refine ⟨v,fun w => hv w (Finset.mem_univ _),?_⟩
  have hxd (z : Fin q → Fin (M+1)) :
      |dotT (productVec (meshFactors z)) (r z) - a*dotT (productVec u) (productVec (meshFactors z))^2|≤rho*a :=
    noisy_score_error a rho ha hr u _ _ (norm_productVec _ (fun _ => unit_chart _)) (hnoise z)
  have hcs : dotT (productVec u) (productVec (meshFactors v))^2≤1 := by
    have hu' : normSq (productVec u) = 1 := norm_productVec _ (fun _ => unit_chart _)
    have hv' : normSq (productVec (meshFactors v)) = 1 := norm_productVec _ (fun _ => unit_chart _)
    have h := cs_sq (productVec u) (productVec (meshFactors v))
    rw [hu', hv', mul_one] at h
    exact h
  have htop := (abs_le.mp (hxd v)).2
  have hbot := (abs_le.mp (hxd w)).1
  have hwv := hv w (Finset.mem_univ _)
  apply abs_le.mpr
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hover ha.le,
    mul_le_mul_of_nonneg_left hcs ha.le, mul_le_mul_of_nonneg_right hrmax ha.le]

#print axioms precision_upper
#print axioms high_precision_one_query
#print axioms coarse_precision_upper
end NoisyProduct
