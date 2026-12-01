import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace UniformPolicy

def motion : ℝ → List ℝ → ℝ
  | _, [] => 0
  | a,b::bs => |b-a| + motion b bs

def lastHeight (a : ℝ) (bs : List ℝ) : ℝ := bs.getLastD a

theorem motion_join (a : ℝ) (bs cs : List ℝ) :
    motion a (bs++cs) = motion a bs + motion (lastHeight a bs) cs := by
  induction bs generalizing a with
  | nil => simp [motion,lastHeight]
  | cons b bs ih =>
    simp only [List.cons_append,motion,ih,add_assoc]
    cases bs <;> rfl

theorem motion_up (a : ℝ) (bs : List ℝ)
    (h : (a::bs).Pairwise (· ≤ ·)) :
    motion a bs = lastHeight a bs - a := by
  induction bs generalizing a with
  | nil => simp [lastHeight,motion]
  | cons b bs ih =>
    have hb : a ≤ b := List.rel_of_pairwise_cons h (by simp)
    have ht : (b::bs).Pairwise (· ≤ ·) := List.Pairwise.of_cons h
    rw [motion,abs_of_nonneg (sub_nonneg.mpr hb),ih b ht]
    have eq : lastHeight a (b::bs) = lastHeight b bs := by
      cases bs <;> rfl
    rw [eq]
    ring

theorem motion_down (a : ℝ) (bs : List ℝ)
    (h : (a::bs).Pairwise (· ≥ ·)) :
    motion a bs = a - lastHeight a bs := by
  induction bs generalizing a with
  | nil => simp [lastHeight,motion]
  | cons b bs ih =>
    have hb : b ≤ a := List.rel_of_pairwise_cons h (by simp)
    have ht : (b::bs).Pairwise (· ≥ ·) := List.Pairwise.of_cons h
    rw [motion,abs_of_nonpos (sub_nonpos.mpr hb),ih b ht]
    have eq : lastHeight a (b::bs) = lastHeight b bs := by
      cases bs <;> rfl
    rw [eq]
    ring

theorem lastHeight_mem (a : ℝ) (bs : List ℝ) : lastHeight a bs ∈ a::bs := by
  induction bs generalizing a with
  | nil => simp [lastHeight]
  | cons b bs ih =>
    have e : lastHeight a (b::bs) = lastHeight b bs := by cases bs <;> rfl
    simpa [e, List.mem_cons] using (Or.inr (ih b) : lastHeight b bs = a ∨ lastHeight b bs ∈ b::bs)

theorem monotone_segment_motion (a : ℝ) (bs : List ℝ) (H : ℝ)
    (h : (a::bs).Pairwise (· ≤ ·) ∨ (a::bs).Pairwise (· ≥ ·))
    (hH : ∀ x ∈ a::bs, |x| ≤ H) :
    motion a bs ≤ 2*H := by
  have ha := abs_le.mp (hH a (by simp))
  have hb := abs_le.mp (hH _ (lastHeight_mem a bs))
  rcases h with h | h
  · rw [motion_up a bs h]
    linarith only [ha.1,hb.2]
  · rw [motion_down a bs h]
    linarith only [ha.2,hb.1]

def quad (a b c x : ℝ) := a*x^2+b*x+c

theorem quad_diff (a b c x y : ℝ) :
    quad a b c y - quad a b c x = (y-x)*(a*(y+x)+b) := by unfold quad; ring

theorem quad_mono (a b c x y : ℝ) (hxy : x ≤ y) (hx : 0 ≤ 2*a*x+b)
    (hy : 0 ≤ 2*a*y+b) : quad a b c x ≤ quad a b c y := by
  have hp : 0 ≤ a*(y+x)+b := by linarith only [hx,hy]
  exact sub_nonneg.mp (quad_diff a b c x y ▸ mul_nonneg (sub_nonneg.mpr hxy) hp)

theorem quad_anti (a b c x y : ℝ) (hxy : x ≤ y) (hx : 2*a*x+b ≤ 0)
    (hy : 2*a*y+b ≤ 0) : quad a b c y ≤ quad a b c x := by
  have hp : a*(y+x)+b ≤ 0 := by linarith only [hx,hy]
  apply sub_nonpos.mp
  rw [quad_diff]
  exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hxy) hp

end UniformPolicy
#print axioms UniformPolicy.monotone_segment_motion
#print axioms UniformPolicy.quad_mono

