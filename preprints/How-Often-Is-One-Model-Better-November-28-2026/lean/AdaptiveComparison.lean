import TieWidth
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped BigOperators
namespace PairedDiscordance

abbrev PairHistory (T : Type*) := List (T × Outcome)
variable {T Y : Type*}

def PairTree.pathExpect (p : PairHistory T → OutcomeLaw T) (f : Y → ℝ)
    (t : PairTree T Y) (h : PairHistory T) : ℝ :=
  match t with
  | .stop y => f y
  | .sample i t => ∑ o, (p h).mass i o * (t o).pathExpect p f ((i,o)::h)

theorem PairTree.pathExpect_nonneg (p : PairHistory T → OutcomeLaw T) (f : Y → ℝ)
    (hf : ∀ y, 0 ≤ f y) (t : PairTree T Y) (h : PairHistory T) :
    0 ≤ t.pathExpect p f h := by
  induction t generalizing h with
  | stop y => exact hf y
  | sample i next ih =>
    exact Finset.sum_nonneg fun o _ => mul_nonneg ((p h).nonneg i o) (ih o _)

theorem likelihood_cauchy {A : Type*} [Fintype A] (p q z : A → ℝ)
    (hq : ∀ a, 0 ≤ q a) (hs : ∀ a, q a = 0 → p a = 0) :
    (∑ a, p a*z a)^2 ≤ (∑ a, (p a)^2/q a) * (∑ a, q a*(z a)^2) := by
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
  · exact fun a _ => div_nonneg (sq_nonneg _) (hq a)
  · exact fun a _ => mul_nonneg (hq a) (sq_nonneg _)
  · intro a _
    by_cases h : q a = 0
    · simp [h,hs a h]
    · field_simp [h]; ring

theorem PairTree.event_comparison (p q : PairHistory T → OutcomeLaw T) (r : ℝ)
    (hr : 1 ≤ r) (hs : ∀ h i o, (q h).mass i o = 0 → (p h).mass i o = 0)
    (hc : ∀ h i, (∑ o, ((p h).mass i o)^2/(q h).mass i o) ≤ r)
    (e : Y → Prop) (t : PairTree T Y) (h : PairHistory T) (B : ℕ) (ht : t.Capped B) :
    (t.pathExpect p (ind e) h)^2 ≤ r^B * t.pathExpect q (ind e) h := by
  classical
  induction t generalizing B h with
  | stop y =>
    have hrB : 1 ≤ r^B := one_le_pow₀ hr
    by_cases hh : e y <;> simp [PairTree.pathExpect,ind,hh,hrB]
  | sample i next ih =>
    obtain ⟨hB, ht'⟩ := ht
    let Z (o : Outcome) := (next o).pathExpect p (ind e) ((i,o)::h)
    let W (o : Outcome) := (next o).pathExpect q (ind e) ((i,o)::h)
    change (∑ o, (p h).mass i o * Z o)^2 ≤ r^B * ∑ o, (q h).mass i o * W o
    have hpow : r^B = r * r^(B-1) := by
      conv_lhs => rw [show B=(B-1)+1 by omega, pow_succ, mul_comm]
    calc
      _ ≤ (∑ o, ((p h).mass i o)^2/(q h).mass i o) * ∑ o, (q h).mass i o*(Z o)^2 :=
        likelihood_cauchy _ _ _ ((q h).nonneg i) (hs h i)
      _ ≤ r * ∑ o, (q h).mass i o*(Z o)^2 := by
        apply mul_le_mul_of_nonneg_right (hc h i)
        exact Finset.sum_nonneg fun o _ => mul_nonneg ((q h).nonneg i o) (sq_nonneg _)
      _ ≤ r * ∑ o, (q h).mass i o*(r^(B-1)*W o) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact Finset.sum_le_sum fun o _ => mul_le_mul_of_nonneg_left
          (ih o ((i,o)::h) _ (ht' o)) ((q h).nonneg i o)
      _ = _ := by
        rw [hpow, mul_assoc]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro o _
        ring

theorem weighted_mixture_square {S : Type*} [Fintype S] (w z : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hn : (∑ s, w s)=1) :
    (∑ s, w s*z s)^2 ≤ ∑ s, w s*(z s)^2 := by
  have h : (∑ s, w s*z s)^2 ≤ (∑ s,w s)*(∑ s,w s*(z s)^2) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
    · exact fun i _ => hw i
    · exact fun i _ => mul_nonneg (hw i) (sq_nonneg _)
    · intro i _
      ring
  simpa only [hn,one_mul] using h

theorem adaptive_seed_comparison {S : Type*} [Fintype S] (w : S → ℝ)
    (hw : ∀ s, 0 ≤ w s) (hn : (∑ s,w s)=1) (t : S → PairTree T Y)
    (B : ℕ) (ht : ∀ s, (t s).Capped B)
    (p q : PairHistory T → OutcomeLaw T) (r : ℝ)
    (hr : 1 ≤ r) (hs : ∀ h i o, (q h).mass i o = 0 → (p h).mass i o = 0)
    (hc : ∀ h i, (∑ o, ((p h).mass i o)^2/(q h).mass i o) ≤ r) (e : Y → Prop) :
    (∑ s, w s * (t s).pathExpect p (ind e) [])^2 ≤
    r^B * ∑ s, w s * (t s).pathExpect q (ind e) [] := by
  calc
    _ ≤ ∑ s, w s*((t s).pathExpect p (ind e) [])^2 :=
      weighted_mixture_square w _ hw hn
    _ ≤ ∑ s, w s*(r^B * (t s).pathExpect q (ind e) []) :=
      Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
        (PairTree.event_comparison p q r hr hs hc e (t s) [] B (ht s)) (hw s)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring

end PairedDiscordance
#print axioms PairedDiscordance.adaptive_seed_comparison
