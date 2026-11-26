import LegalTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CompatibleCompactor

open DyadicCompactor
variable {A : Type*} [LinearOrder A]

/-- Normalized loss contributed by the prescribed odd compactions below h. -/
noncomputable def debt (B : ℕ → ℕ) (odd : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | h+1 => debt B odd h + if odd h then 1/(2*(B h : ℝ)) else 0

def outSize (B : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | h+1 => B h

structure Witness (B : ℕ → ℕ) (odd : ℕ → Bool) (q : A) (h len low : ℕ) where
  tree : Tree A
  keys : List A
  run : Runs B tree h keys
  len_eq : keys.length = len
  low_eq : plainRank q keys = low
  rank_eq : (plainRank q tree.input : ℝ) =
    2^h * ((low : ℝ) + (len : ℝ) * debt B odd h)

def Witness.quiet {B : ℕ → ℕ} {odd : ℕ → Bool} {q : A}
    {h m n r s : ℕ} (x : Witness B odd q h m r) (y : Witness B odd q h n s)
    (small : m+n < 2*B h) : Witness B odd q h (m+n) (r+s) where
  tree := .merge x.tree y.tree
  keys := x.keys ++ y.keys
  run := .quiet x.run y.run (by simpa [x.len_eq,y.len_eq] using small)
  len_eq := by simp [x.len_eq,y.len_eq]
  low_eq := by simp [plainRank_append,x.low_eq,y.low_eq]
  rank_eq := by
    simp only [Tree.input,plainRank_append,Nat.cast_add,x.rank_eq,y.rank_eq]
    ring

def parity (odd : ℕ → Bool) (h : ℕ) : ℕ := if odd h then 1 else 0

def Witness.compact {B : ℕ → ℕ} {odd : ℕ → Bool} {q : A}
    {h m n r s target : ℕ}
    (x : Witness B odd q h m r) (y : Witness B odd q h n s)
    (pos : 0 < B h) (normal : B h < 2*B (h+1))
    (full : m+n = 2*B h) (low : r+s = 2*target + parity odd h) :
    Witness B odd q (h+1) (B h) target := by
  have len : (x.keys ++ y.keys).length = 2*B h := by simpa [x.len_eq,y.len_eq] using full
  have hc := exact_compact q len
  refine ⟨.merge x.tree y.tree,half (sorted (x.keys++y.keys)),.compact x.run y.run len normal,hc.1,?_,?_⟩
  · rw [hc.2,plainRank_append,x.low_eq,y.low_eq,low]
    unfold parity
    split <;> omega
  · have he : (r:ℝ)+s=2*target+(parity odd h : ℝ) := by exact_mod_cast low
    have hf : (m:ℝ)+n=2*B h := by exact_mod_cast full
    have hp : (B h : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt pos)
    simp only [Tree.input,plainRank_append,Nat.cast_add,x.rank_eq,y.rank_eq,debt,pow_succ]
    rw [← mul_add]
    have eq : (r:ℝ) + ↑m * debt B odd h + (↑s + ↑n * debt B odd h) =
        (r:ℝ)+s+((m:ℝ)+n)*debt B odd h := by ring
    rw [eq,he,hf]
    unfold parity
    cases hh : odd h <;> simp only [hh,Bool.false_eq_true,if_false,if_true,Nat.cast_zero,Nat.cast_one] <;> field_simp <;> ring

/-- Combine independently realizable children, with no overflow. -/
theorem pack_quiet {B : ℕ → ℕ} {odd : ℕ → Bool} {q : A} {h C : ℕ}
    (pos : 0 < C) (ds : List ℕ) (nonempty : ds ≠ []) (small : ds.length * C < 2*B h)
    (child : ∀ r ∈ ds, Nonempty (Witness B odd q h C r)) :
    Nonempty (Witness B odd q h (ds.length * C) ds.sum) := by
  induction ds with
  | nil => contradiction
  | cons a t ih =>
    obtain ⟨x⟩ := child a (by simp)
    by_cases hz : t = []
    · subst t
      exact ⟨by simpa using x⟩
    · have ht : t.length*C < 2*B h := by
        simp only [List.length_cons,Nat.succ_mul] at small
        omega
      obtain ⟨y⟩ := ih hz ht (fun r hr => child r (by simp [hr]))
      have hs : C + t.length*C < 2*B h := by
        simpa [Nat.succ_mul,Nat.add_comm] using small
      exact ⟨by simpa [Nat.succ_mul,Nat.add_comm,Nat.add_left_comm] using x.quiet y hs⟩

theorem pack_full {B : ℕ → ℕ} {odd : ℕ → Bool} {q : A} {h C target : ℕ}
    (pos : 0 < C) (pb : 0 < B h) (nb : B h < 2*B (h+1))
    (ds : List ℕ) (many : 2 ≤ ds.length) (full : ds.length*C = 2*B h)
    (low : ds.sum = 2*target + parity odd h)
    (child : ∀ r ∈ ds, Nonempty (Witness B odd q h C r)) :
    Nonempty (Witness B odd q (h+1) (B h) target) := by
  cases ds with
  | nil => simp at many
  | cons a t =>
    have nt : t ≠ [] := by intro e; simp [e] at many
    have ht : t.length*C < 2*B h := by
      simp only [List.length_cons,Nat.succ_mul] at full
      omega
    obtain ⟨x⟩ := child a (by simp)
    obtain ⟨y⟩ := pack_quiet pos t nt ht (fun r hr => child r (by simp [hr]))
    have hf : C+t.length*C = 2*B h := by simpa [Nat.succ_mul,Nat.add_comm] using full
    exact ⟨x.compact y pb nb hf low⟩

#print axioms Witness.compact
#print axioms pack_full

end CompatibleCompactor

namespace CompatibleCompactor
open DyadicCompactor
variable {A : Type*} [LinearOrder A]

def window (a : ℕ) (h : ℕ) : Bool := decide (a ≤ h)

theorem outSize_pos {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) (h : ℕ) :
    0 < outSize B h := by cases h <;> simp [outSize,pos]

theorem outSize_dvd {B : ℕ → ℕ} (dvd : ∀ h, B h ∣ B (h+1)) (h : ℕ) :
    outSize B h ∣ B h := by
  cases h with
  | zero => simp [outSize]
  | succ h => exact dvd h

theorem demands_fraction {M S x B C r : ℕ} (hM : 0 < M) (hB : 0 < B) (hC : 0 < C)
    (hfull : M*C = 2*B) (hS : S ≤ 2*r+1) (hx : x ∈ demands M S) :
    (x : ℝ)/(C : ℝ) ≤ (r : ℝ)/(B : ℝ) + 1/(C : ℝ) := by
  have h := demands_mul_le hM hx
  have hi : M*x ≤ 2*r+M := by omega
  have he : (M:ℝ)*C = 2*B := by exact_mod_cast hfull
  have hineq : (M:ℝ)*x ≤ 2*r+M := by exact_mod_cast hi
  have cp : (0:ℝ) < C := by exact_mod_cast hC
  have bp : (0:ℝ) < B := by exact_mod_cast hB
  have hh := mul_le_mul_of_nonneg_right hineq cp.le
  have hrewrite : ((M:ℝ)*x)*C = (2*(B:ℝ))*x := by
    rw [show (M:ℝ)*x*C = ((M:ℝ)*C)*x by ring,he]
  have hrewrite' : (2*(r:ℝ)+M)*C = 2*(r:ℝ)*C + 2*B := by rw [add_mul,he]
  rw [hrewrite,hrewrite'] at hh
  have hv : ((x:ℝ)-1)*(B:ℝ) ≤ (r:ℝ)*C := by nlinarith
  have hs := (le_div_iff₀ bp).2 hv
  calc
    _ ≤ (((r:ℝ)*C)/(B:ℝ)+1)/(C:ℝ) :=
      div_le_div_of_nonneg_right (by linarith) cp.le
    _ = _ := by field_simp

theorem realize {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi)
    (a : ℕ) (f : ℕ → ℝ)
    (lt_one : ∀ j, a ≤ j → f j < 1)
    (recip_step : ∀ j, a ≤ j → f (j+1) + 1/(B j : ℝ) ≤ f j)
    (h r : ℕ) (capR : r ≤ outSize B h)
    (fracR : ∀ j, h = j+1 → a ≤ j → (r : ℝ)/(B j : ℝ) ≤ f j) :
    Nonempty (Witness B (window a) q h (outSize B h) r) := by
  induction h generalizing r with
  | zero =>
    have hr : r = 0 ∨ r = 1 := by simp [outSize] at capR; omega
    rcases hr with rfl | rfl
    · exact ⟨.mk (.leaf hi) [hi] (.leaf hi) rfl
        (by simp [plainRank,not_le_of_gt hhi])
        (by simp [Tree.input,plainRank,not_le_of_gt hhi,debt])⟩
    · exact ⟨.mk (.leaf lo) [lo] (.leaf lo) rfl
        (by simp [plainRank,hlo]) (by simp [Tree.input,plainRank,hlo,debt])⟩
  | succ h ih =>
    let C := outSize B h
    have hC : 0 < C := outSize_pos pos h
    obtain ⟨N,hN⟩ := outSize_dvd dvd h
    change B h = C*N at hN
    have hNp : 0 < N := by
      by_contra! e
      have hn : N = 0 := by omega
      have := pos h
      simp [hn] at hN
      omega
    let M := 2*N
    let S := 2*r + parity (window a) h
    have hM : 0 < M := by dsimp [M]; omega
    have hmany : 2 ≤ M := by dsimp [M]; omega
    have hfull : M*C = 2*B h := by rw [hN]; dsimp [M]; ac_rfl
    have hpS : S ≤ 2*r+1 := by unfold S parity; split <;> omega
    have hsS : S ≤ 2*B h := by
      change r ≤ B h at capR
      by_cases ha : a ≤ h
      · have hr := (fracR h rfl ha).trans_lt (lt_one h ha)
        have bp : (0:ℝ) < B h := by exact_mod_cast pos h
        have hlt := (div_lt_iff₀ bp).1 hr
        have hlt' : r < B h := by exact_mod_cast (show (r:ℝ) < B h by simpa using hlt)
        omega
      · simp [S,parity,window,ha]; omega
    have hdvd := dvd h
    have hn : B h < 2*B (h+1) := by
      obtain ⟨k,hk⟩ := hdvd
      have hnz : k ≠ 0 := by intro e; have := pos (h+1); simp [e] at hk; omega
      have hle : B h ≤ B (h+1) := by
        rw [hk]
        exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hnz)
      have := pos h
      omega
    let ds := demands M S
    have hlen : ds.length = M := demands_length hM
    refine pack_full hC (pos h) hn ds (hlen ▸ hmany) ?_ ?_ ?_
    · rw [hlen,hfull]
    · exact demands_sum hM
    · intro t ht
      have htcap := demands_capacity hM (hfull ▸ hsS) ht
      refine ih t htcap ?_
      intro j eq ha
      have hpar : a ≤ h := by omega
      have b := demands_fraction hM (pos h) hC hfull hpS ht
      have hEq : C = B j := by simp [C,eq,outSize]
      rw [hEq] at b
      have hix : h = j+1 := eq
      have hparb := fracR h rfl hpar
      rw [hix] at b hparb
      linarith [recip_step j ha]

#print axioms realize
end CompatibleCompactor

namespace CompatibleCompactor
open DyadicCompactor
variable {A : Type*} [LinearOrder A]

theorem debt_step_of_window {B : ℕ → ℕ} {a h : ℕ} (ha : a ≤ h) :
    debt B (window a) (h+1) = debt B (window a) h+1/(2*(B h : ℝ)) := by
  simp [debt,window,ha]

theorem debt_nonneg (B : ℕ → ℕ) (odd : ℕ → Bool) (h : ℕ) :
    0 ≤ debt B odd h := by
  induction h with
  | zero => simp [debt]
  | succ h ih =>
    rw [debt]
    apply add_nonneg ih
    split <;> positivity

theorem debt_mono (B : ℕ → ℕ) (odd : ℕ → Bool) :
    Monotone (debt B odd) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [debt]
  apply le_add_of_nonneg_right
  split <;> positivity

/-- Exact finite-window loss under actual quiet/full sorted right merges.
The bound twice debt ≤ 1 is the reciprocal sum feasibility condition. -/
theorem finite_window {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi)
    {a top : ℕ} (ha : a ≤ top) (budget : 2*debt B (window a) (top+1) ≤ 1) :
    ∃ (T : Tree A) (keys : List A),
      Runs B T (top+1) keys ∧
      keys.length = B top ∧ plainRank q keys = 0 ∧
      T.input.length = 2^(top+1) * B top ∧
      (plainRank q T.input : ℝ) = (T.input.length : ℝ) * debt B (window a) (top+1) := by
  let f := fun j => 2*debt B (window a) top - 2*debt B (window a) j
  have lt_top : 2*debt B (window a) top < 1 := by
    have bp : (0:ℝ)<B top := by exact_mod_cast pos top
    have hp : 0 < 1/(2*(B top:ℝ)) := by positivity
    rw [debt_step_of_window ha] at budget
    linarith
  have hf_lt (j : ℕ) (_ : a ≤ j) : f j < 1 := by
    dsimp [f]
    linarith [debt_nonneg B (window a) j]
  have hf_step (j : ℕ) (hj : a ≤ j) : f (j+1)+1/(B j:ℝ) ≤ f j := by
    dsimp [f]
    rw [debt_step_of_window hj]
    have e : 1/(B j:ℝ) = 2*(1/(2*(B j:ℝ))) := by ring
    rw [e]
    linarith
  have frac : ∀ j, top+1 = j+1 → a ≤ j → (0:ℝ)/(B j:ℝ) ≤ f j := by
    intro j hj _
    have he : j=top := by omega
    simp [f,he]
  obtain ⟨t⟩ := realize pos dvd hlo hhi a f hf_lt hf_step (top+1) 0 (Nat.zero_le _) (by simpa using frac)
  have hl : t.keys.length = B top := t.len_eq
  have hm := (runs_mass B pos t.run).2
  rw [hl] at hm
  refine ⟨t.tree,t.keys,t.run,hl,t.low_eq,hm,?_⟩
  rw [t.rank_eq,hm]
  simp [outSize,Nat.cast_mul,pow_succ,mul_assoc]

#print axioms finite_window
end CompatibleCompactor
