import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace ObliviousChores

abbrev Agent (s : ℕ) := Fin (s*s)
abbrev Draw (s : ℕ) := Fin s → Agent s

def fallback (s : ℕ) : Fin s ↪ Agent s where
  toFun i := ⟨i.val, by have h := i.isLt; nlinarith⟩
  inj' a b h := Fin.ext (congrArg (fun x : Agent s => x.val) h)

noncomputable def eligible {s : ℕ} (d : Draw s) : Finset (Agent s) := by
  classical
  exact if Function.Injective d then Finset.univ.image d else Finset.univ.map (fallback s)

theorem eligible_card {s : ℕ} (d : Draw s) : (eligible d).card=s := by
  classical
  unfold eligible
  split
  · rename_i h
    rw [Finset.card_image_of_injective _ h,Finset.card_univ,Fintype.card_fin]
  · simp

theorem eligible_self {s : ℕ} (d : Draw s) (hd : Function.Injective d) :
    eligible d=Finset.univ.image d := by
  classical
  exact if_pos hd

def prefixLoad {s : ℕ} (p : Draw s) (i : Agent s) : ℕ :=
  (Finset.univ.filter (fun j => p j=i)).card

def load {s : ℕ} (p : Draw s) (a i : Agent s) : ℕ :=
  prefixLoad p i + if a=i then 1 else 0

noncomputable def share {s : ℕ} (d : Draw s) (i : Agent s) : ℝ := by
  classical
  exact (s:ℝ)/(s*s)+(if i∈eligible d then 1/(s:ℝ) else 0)

theorem share_le {s : ℕ} (hs : 0<s) (d : Draw s) (i : Agent s) : share d i ≤ 2/(s:ℝ) := by
  classical
  have h : (0:ℝ)<s := by exact_mod_cast hs
  have eq : (s:ℝ)/(s*s)=1/(s:ℝ) := by field_simp
  rw [share,eq]
  split
  · rw [← add_div]; norm_num
  · rw [add_zero]; exact div_le_div_of_nonneg_right (by norm_num) h.le

/-- Unit chores, so deleting any one assigned job subtracts exactly one. -/
def Pass {s : ℕ} (α : ℝ) (d p : Draw s) (a : Agent s) : Prop :=
  ∀ i, (load p a i : ℝ) - 1 ≤ α * share d i

theorem two_jobs_fail {s : ℕ} (hs : 0<s) (α : ℝ) (hα : 0≤α)
    (h : 2*α<(s:ℝ)) (d p : Draw s) (a i : Agent s) (hi : 2≤load p a i) :
    ¬ Pass α d p a := by
  intro H
  have v := (H i).trans (mul_le_mul_of_nonneg_left (share_le hs d i) hα)
  have h₁ : (0:ℝ)<s := by exact_mod_cast hs
  have he : α * (2 / (s:ℝ)) = (2*α)/(s:ℝ) := by ring
  rw [he] at v
  have h₂ : (2:ℝ)≤(load p a i:ℝ) := by exact_mod_cast hi
  have hlt : (2*α)/(s:ℝ)<1 := (div_lt_iff₀ h₁).2 (by simpa using h)
  linarith

theorem overload_repeat {s : ℕ} (p : Draw s) (a : Agent s)
    (h : ¬Function.Injective p) : ∃ i, 2≤load p a i := by
  unfold Function.Injective at h
  push_neg at h
  obtain ⟨u,v,huv,hn⟩ := h
  let i := p u
  have sub : ({u,v} : Finset (Fin s)) ⊆ Finset.univ.filter (fun j => p j=i) := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl|hx
    · simp [i]
    · rw [Finset.mem_singleton.mp hx]
      simp [i,huv]
  have h₂ := Finset.card_le_card sub
  rw [Finset.card_insert_of_not_mem (by simpa using hn),Finset.card_singleton] at h₂
  exact ⟨i,h₂.trans (Nat.le_add_right _ _)⟩

theorem overload_hidden {s : ℕ} (p : Draw s) (a : Agent s) (ha : a∈eligible p) :
    ∃ i, 2≤load p a i := by
  by_cases h : Function.Injective p
  · rw [eligible_self p h] at ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    refine ⟨p j,?_⟩
    have hpos : 0 < prefixLoad p (p j) :=
      Finset.card_pos.mpr ⟨j,by simp⟩
    simp [load]
    omega
  · exact overload_repeat p a h

/-- The one hidden draw equal to the complete prefix assignment always
forces a loss, independent of how the final eligible job is assigned. -/
theorem fail_at_own_draw {s : ℕ} (hs : 0<s) (α : ℝ) (hα : 0≤α)
    (h : 2*α<(s:ℝ)) (p : Draw s) (a : Agent s) (ha : a∈eligible p) : ¬Pass α p p a := by
  obtain ⟨i,hi⟩ := overload_hidden p a ha
  exact two_jobs_fail hs α hα h _ _ _ _ hi

end ObliviousChores
#print axioms ObliviousChores.fail_at_own_draw
