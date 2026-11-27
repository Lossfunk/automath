import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace Catalytic

inductive LeftData (F : Type*) : ℕ → Type _
  | nil : LeftData F 0
  | node {h : ℕ} : F → LeftData F h → LeftData F h → LeftData F (h+1)

structure Bank (F : Type*) (h : ℕ) where
  total : F
  left : LeftData F h

variable {F : Type*} [CommRing F]

def bankPrefix : {h : ℕ} → Bank F h → ℕ → F
  | 0, ⟨a,.nil⟩, t => if 0<t then a else 0
  | h+1, ⟨a,.node l L R⟩, t =>
    if t≤2^h then bankPrefix (h := h) ⟨l,L⟩ t
    else l + bankPrefix (h := h) ⟨a-l,R⟩ (t-2^h)

def bankAdd : {h : ℕ} → Bank F h → ℕ → F → Bank F h
  | 0, ⟨a,.nil⟩, _, d => ⟨a+d,.nil⟩
  | h+1, ⟨a,.node l L R⟩, j, d =>
    if j<2^h then
      ⟨a+d,.node (l+d) (bankAdd (h := h) ⟨l,L⟩ j d).left R⟩
    else
      ⟨a+d,.node l L (bankAdd (h := h) ⟨a-l,R⟩ (j-2^h) d).left⟩

theorem bankAdd_total {h : ℕ} (t : Bank F h) (j : ℕ) (d : F) :
    (bankAdd t j d).total = t.total+d := by
  rcases t with ⟨a,T⟩
  cases T with
  | nil => rfl
  | node l L R =>
    simp only [bankAdd]
    split_ifs <;> rfl

theorem bankPrefix_full {h : ℕ} (t : Bank F h) :
    bankPrefix t (2^h) = t.total := by
  induction h with
  | zero =>
    rcases t with ⟨a,T⟩
    cases T
    simp [bankPrefix]
  | succ h ih =>
    rcases t with ⟨a,T⟩
    cases T with
    | node l L R =>
      simp only [bankPrefix]
      have hn : 0 < (2 : ℕ)^h := by positivity
      have hneq : ¬(2 : ℕ)^(h+1) ≤ 2^h := by rw [pow_succ]; omega
      have hsub : (2 : ℕ)^(h+1) - 2^h = 2^h := by rw [pow_succ]; omega
      rw [if_neg hneq,hsub,ih]
      simp

theorem bankPrefix_add {h : ℕ} (t : Bank F h) (j k : ℕ) (d : F)
    (hj : j<2^h) (hk : k≤2^h) :
    bankPrefix (bankAdd t j d) k = bankPrefix t k + if j<k then d else 0 := by
  induction h generalizing j k with
  | zero =>
    rcases t with ⟨a,T⟩
    cases T
    have hj' : j=0 := by simpa using hj
    subst j
    by_cases h : 0<k <;> simp [bankPrefix,bankAdd,h]
  | succ h ih =>
    rcases t with ⟨a,T⟩
    cases T with
    | node l L R =>
      rw [pow_succ] at hj hk
      by_cases hJ : j < 2^h <;> by_cases hK : k ≤ 2^h
      · simp only [bankAdd, hJ, if_true, bankPrefix, hK]
        have he : (⟨l+d,(bankAdd (h := h) ⟨l,L⟩ j d).left⟩ : Bank F h) =
          bankAdd (h := h) ⟨l,L⟩ j d := by
          have htot := bankAdd_total (⟨l,L⟩ : Bank F h) j d
          rw [← htot]
        rw [he,ih _ _ _ hJ hK]
      · simp only [bankAdd, hJ, if_true, bankPrefix, hK, if_false]
        have htt : a+d-(l+d)=a-l := by ring
        have hjk : j<k := by omega
        simp [htt,hjk]
        ring
      · have hjk : ¬j<k := by omega
        simp [bankAdd,bankPrefix,hJ,hK,hjk]
      · simp only [bankAdd, hJ, if_false, bankPrefix, hK]
        have he : (⟨a+d-l,(bankAdd (h := h) ⟨a-l,R⟩ (j-2^h) d).left⟩ : Bank F h) =
          bankAdd (h := h) ⟨a-l,R⟩ (j-2^h) d := by
          have htot := bankAdd_total (⟨a-l,R⟩ : Bank F h) (j-2^h) d
          rw [show a+d-l = (a-l)+d by ring, ← htot]
        rw [he,ih ⟨a-l,R⟩ (j-2^h) (k-2^h) (by omega) (by omega)]
        have hh : j-2^h<k-2^h ↔ j<k := by omega
        rw [show (if j-2^h<k-2^h then d else 0) = (if j<k then d else 0) by simp [hh]]
        ring

#print axioms bankPrefix_add
end Catalytic

namespace Catalytic
variable {F : Type*} [CommRing F]

theorem bankPrefix_zero {h : ℕ} (t : Bank F h) : bankPrefix t 0 = 0 := by
  induction h with
  | zero =>
    rcases t with ⟨a,T⟩
    cases T
    simp [bankPrefix]
  | succ h ih =>
    rcases t with ⟨a,T⟩
    cases T with
    | node l L R =>
      simpa [bankPrefix] using ih ⟨l,L⟩

theorem bank_ext_by_prefix {h : ℕ} (s t : Bank F h)
    (he : ∀ k, k≤2^h → bankPrefix s k = bankPrefix t k) : s=t := by
  have htotal := he (2^h) le_rfl
  rw [bankPrefix_full,bankPrefix_full] at htotal
  induction h with
  | zero =>
    rcases s with ⟨a,L⟩; rcases t with ⟨b,R⟩
    cases L; cases R
    change a=b at htotal
    subst b
    rfl
  | succ h ih =>
    rcases s with ⟨a,S⟩
    rcases t with ⟨b,T⟩
    cases S with
    | node l SL SR =>
      cases T with
      | node m TL TR =>
        have hL : (⟨l,SL⟩ : Bank F h) = ⟨m,TL⟩ := by
          apply ih
          · intro k hk
            have hh := he k (by rw [pow_succ]; omega)
            simpa only [bankPrefix,hk,if_true] using hh
          · have ee := he (2^h) (by rw [pow_succ]; omega)
            simpa [bankPrefix,bankPrefix_full] using ee
        have hm := congrArg Bank.total hL
        have ht := congrArg Bank.left hL
        change l=m at hm
        change SL=TL at ht
        subst m; subst TL
        change a=b at htotal
        subst b
        have hR : (⟨a-l,SR⟩ : Bank F h) = ⟨a-l,TR⟩ := by
          apply ih
          · intro k hk
            by_cases hzero : k=0
            · simp [hzero,bankPrefix_zero]
            · have hh := he (2^h+k) (by rw [pow_succ]; omega)
              have hh' : ¬ (2:ℕ)^h+k ≤ 2^h := by omega
              have hs : (2:ℕ)^h+k-2^h=k := by omega
              simp only [bankPrefix,hh',if_false,hs] at hh
              exact add_left_cancel hh
          · rfl
        have hR' := congrArg Bank.left hR
        change SR=TR at hR'
        subst TR
        rfl

def bankShift {h : ℕ} (t : Bank F h) (cut : ℕ) (b : F) : Bank F h :=
  let t' := bankAdd t 0 (-b)
  if cut<2^h then bankAdd t' cut (2*b) else t'

theorem bankShift_read {h : ℕ} (t : Bank F h) (cut j : ℕ) (b : F)
    (hj : j<2^h) :
    bankPrefix (bankShift t cut b) (j+1) =
      bankPrefix t (j+1) + if j<cut then -b else b := by
  have h0 : 0<(2:ℕ)^h := by positivity
  have hp : j+1≤2^h := by omega
  have j0 : 0<j+1 := by omega
  by_cases hc : cut<2^h
  · simp only [bankShift,hc,if_true]
    rw [bankPrefix_add _ _ _ _ hc hp,bankPrefix_add _ _ _ _ h0 hp]
    have he : cut<j+1 ↔ ¬j<cut := by omega
    by_cases hjc : j<cut
    · simp [he,hjc,j0]
    · simp [he,hjc,j0]
      ring
  · simp only [bankShift,hc,if_false]
    rw [bankPrefix_add _ _ _ _ h0 hp]
    have hjc : j<cut := by omega
    simp [hjc,j0]

theorem bankShift_restore {h : ℕ} (t : Bank F h) (cut : ℕ) (b : F) :
    bankShift (bankShift t cut b) cut (-b) = t := by
  apply bank_ext_by_prefix
  intro k hk
  cases k with
  | zero => simp [bankPrefix_zero]
  | succ j =>
    have hj : j<2^h := by omega
    rw [bankShift_read _ _ _ _ hj,bankShift_read _ _ _ _ hj]
    by_cases h : j<cut <;> simp [h]

def leftCells {F : Type*} : {h : ℕ} → LeftData F h → ℕ
  | 0, .nil => 0
  | _+1, .node _ L R => 1+leftCells L+leftCells R

theorem total_cells {F : Type*} {h : ℕ} (t : Bank F h) : 1+leftCells t.left=2^h := by
  rcases t with ⟨a,L⟩
  induction L with
  | nil => rfl
  | @node h l L R ihl ihr =>
    change 1+leftCells L=2^h at ihl
    change 1+leftCells R=2^h at ihr
    simp only [leftCells, pow_succ]
    omega

/-- Upper bound on array positions accessed by a point update: total plus at
    most one left subtotal per tree level. The tree has implicit indices. -/
def updateVisits : ℕ → ℕ
  | 0 => 1
  | h+1 => 1+updateVisits h

def queryVisits : ℕ → ℕ
  | 0 => 1
  | h+1 => 1+queryVisits h

theorem visit_count (h : ℕ) : updateVisits h+updateVisits h+queryVisits h = 3*(h+1) := by
  induction h with
  | zero => rfl
  | succ h ih => dsimp [updateVisits,queryVisits]; omega

#print axioms bank_ext_by_prefix
#print axioms bankShift_read
#print axioms bankShift_restore
#print axioms total_cells
#print axioms visit_count
end Catalytic
