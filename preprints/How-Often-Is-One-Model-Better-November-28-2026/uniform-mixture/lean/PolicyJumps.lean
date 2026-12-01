import PolicyMaximal
import Mathlib.Data.List.Sort
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

noncomputable section
namespace UniformPolicy

abbrev Jump := ℕ × ℝ

def signed (xs : List Jump) (f : List Jump → ℝ) : ℝ :=
  match xs with
  | [] => f []
  | x::xt => (signed xt (fun ys => f (x::ys)) +
      signed xt (fun ys => f ((x.1,-x.2)::ys)))/2

theorem signed_le (xs : List Jump) (f g : List Jump → ℝ)
    (h : ∀ ys, f ys ≤ g ys) :
    signed xs f ≤ signed xs g := by
  induction xs generalizing f g with
  | nil => exact h []
  | cons x xs ih =>
      simp only [signed]
      linarith only [ih _ _ (fun ys => h (x::ys)), ih _ _ (fun ys => h ((x.1,-x.2)::ys))]

theorem signed_congr (xs : List Jump) (f g : List Jump → ℝ)
    (h : ∀ ys, f ys = g ys) : signed xs f = signed xs g := by
  exact congrArg (signed xs) (funext h)

theorem signed_perm {xs ys : List Jump} (h : xs.Perm ys)
    (f : List Jump → ℝ) (hf : ∀ a b : List Jump, a.Perm b → f a = f b) :
    signed xs f = signed ys f := by
  induction h generalizing f with
  | nil => rfl
  | cons x h ih =>
      simp only [signed]
      rw [ih _ (fun a b h => hf _ _ (h.cons _)),ih _ (fun a b h => hf _ _ (h.cons _))]
  | swap x y z =>
      simp only [signed]
      have aux (a b : Jump) :
          signed z (fun t => f (a::b::t)) = signed z (fun t => f (b::a::t)) :=
        signed_congr _ _ _ (fun t => hf _ _ (List.Perm.swap ..))
      rw [aux y x, aux y (x.1,-x.2), aux (y.1,-y.2) x, aux (y.1,-y.2) (x.1,-x.2)]
      ring
  | trans h1 h2 ih1 ih2 => exact (ih1 f hf).trans (ih2 f hf)

def record : List ℝ → ℝ → ℝ → ℝ
  | [], _, m => m
  | a::as, s, m => record as (s+a) (max m |s+a|)

theorem record_ge_base (as : List ℝ) (s m : ℝ) : m ≤ record as s m := by
  induction as generalizing s m with
  | nil => rfl
  | cons a as ih => exact (le_max_left ..).trans (ih ..)

theorem record_ge_take (as : List ℝ) (s m : ℝ) (hm : |s| ≤ m) (k : ℕ) :
    |s+(as.take k).sum| ≤ record as s m := by
  induction as generalizing s m k with
  | nil => simpa [record] using hm
  | cons a as ih =>
    rcases k with _ | k
    · exact (by simpa using hm : |s+((a::as).take 0).sum| ≤ m).trans (record_ge_base ..)
    · simp only [List.take_succ_cons, List.sum_cons, record, ← add_assoc]
      exact ih (s+a) (max m |s+a|) (le_max_right ..) k

theorem signed_walk (xs : List Jump) (s m : ℝ) :
    signed xs (fun ys => (record (ys.map Prod.snd) s m)^2) =
      walk (xs.map Prod.snd) s m (fun _ b => b^2) := by
  induction xs generalizing s m with
  | nil => rfl
  | cons x xs ih =>
      simp only [signed, List.map_cons, walk,record, ih]
      rw [show s + -x.2 = s-x.2 by ring]

def massAt (ys : List Jump) (t : ℕ) : ℝ :=
  (ys.map fun x => if x.1 ≤ t then x.2 else 0).sum

def peakSq (ys : List Jump) (L : ℕ) : ℝ :=
  (Finset.range (L+1)).sup' ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
    (fun t => massAt ys t ^ 2)

theorem massAt_perm {xs ys : List Jump} (hp : xs.Perm ys) (t : ℕ) :
    massAt xs t = massAt ys t := (hp.map _).sum_eq

theorem peak_perm {xs ys : List Jump} (hp : xs.Perm ys) (L : ℕ) :
    peakSq xs L = peakSq ys L := by
  unfold peakSq
  simp_rw [massAt_perm hp]

theorem zero_mass_of_late (ys : List Jump) (t : ℕ)
    (h : ∀ a ∈ ys, t < a.1) : massAt ys t = 0 := by
  induction ys with
  | nil => rfl
  | cons a ys ih =>
      simp only [massAt,List.map_cons,List.sum_cons]
      rw [if_neg (not_le.mpr (h a (by simp)))]
      simpa [massAt] using ih (fun b hb => h b (by simp [hb]))

theorem mass_eq_sorted_prefix (ys : List Jump)
    (h : ys.Pairwise (fun a b => a.1 ≤ b.1)) (t : ℕ) :
    ∃ k, massAt ys t = ((ys.take k).map Prod.snd).sum := by
  induction ys with
  | nil => exact ⟨0,rfl⟩
  | cons a ys ih =>
    rw [List.pairwise_cons] at h
    by_cases ht : a.1 ≤ t
    · obtain ⟨k,hk⟩ := ih h.2
      refine ⟨k+1,?_⟩
      simpa [massAt, ht] using congrArg (a.2 + ·) hk
    · refine ⟨0,?_⟩
      exact zero_mass_of_late _ _ (fun b hb => by
        rcases List.mem_cons.mp hb with rfl | hin
        · exact lt_of_not_ge ht
        · exact (lt_of_not_ge ht).trans_le (h.1 _ hin))

theorem peak_bounded_sorted (ys : List Jump)
    (h : ys.Pairwise (fun a b => a.1 ≤ b.1)) (L : ℕ) :
    peakSq ys L ≤ (record (ys.map Prod.snd) 0 0)^2 := by
  apply Finset.sup'_le
  intro t _
  obtain ⟨k, h⟩ := mass_eq_sorted_prefix ys h t
  rw [h, List.map_take, ← sq_abs (((ys.map Prod.snd).take k).sum)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  simpa only [zero_add] using
    record_ge_take (ys.map Prod.snd) 0 0 (by simp) k

theorem signed_le_under_order (xs : List Jump) (f g : List Jump → ℝ)
    (h : ∀ ys, ys.Pairwise (fun a b => a.1 ≤ b.1) → f ys ≤ g ys)
    (hx : xs.Pairwise (fun a b => a.1 ≤ b.1)) :
    signed xs f ≤ signed xs g := by
  have hm (ys : List Jump) : List.map Prod.fst ys = xs.map Prod.fst →
      f ys ≤ g ys := by
    intro hp
    apply h
    have aux : (List.map Prod.fst xs).Pairwise (· ≤ ·) := List.pairwise_map.mpr hx
    exact List.pairwise_map.mp (hp ▸ aux : _)
  clear h hx
  induction xs generalizing f g with
  | nil => exact hm [] rfl
  | cons x xs ih =>
      simp only [signed]
      have a := ih _ _ (fun ys h => hm (x::ys) (by simp [h]))
      have b := ih _ _ (fun ys h => hm ((x.1, -x.2)::ys) (by simp [h]))
      linarith only [a,b]

theorem grid_free_jump_maximal (xs : List Jump) (L : ℕ) :
    signed xs (fun ys => peakSq ys L) ≤ 4 * (xs.map fun a => a.2^2).sum := by
  let cmp : Jump → Jump → Bool := fun a b => decide (a.1 ≤ b.1)
  let ys := xs.mergeSort cmp
  have hp : ys.Perm xs := List.mergeSort_perm ..
  have hs : ys.Pairwise (fun a b => a.1 ≤ b.1) := by
    apply (List.pairwise_iff_getElem).mpr
    intro i j hi hj hij
    have h := List.sorted_mergeSort (le:=cmp)
      (fun a b c ha hb => decide_eq_true (le_trans (of_decide_eq_true ha) (of_decide_eq_true hb)))
      (fun a b => by simp [cmp, le_total]) xs
    exact of_decide_eq_true ((List.pairwise_iff_getElem.mp h) i j hi hj hij)
  rw [← signed_perm hp _ (fun _ _ h => peak_perm h L)]
  apply (signed_le_under_order ys _ _ (fun s h => peak_bounded_sorted s h L) hs).trans
  rw [signed_walk]
  have h₂ := maximal_second (ys.map Prod.snd)
  rw [List.map_map] at h₂
  exact h₂.trans_eq (congrArg (4*·) ((hp.map fun a => a.2^2).sum_eq))

end UniformPolicy
#print axioms UniformPolicy.grid_free_jump_maximal

