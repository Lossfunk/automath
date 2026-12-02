import RecourseCount

open scoped BigOperators
namespace ObliviousChores

abbrev Plan (s : ℕ) := Draw s × Agent s

def feasiblePass {s : ℕ} (α : ℝ) :
    (n : ℕ) → Input (Draw s) n → Input (Plan s) n → Prop
  | 0, _, _ => True
  | n+1, d, y => y.1.2∈eligible d.1 ∧ Pass α d.1 y.1.1 y.1.2 ∧ feasiblePass α n d.2 y.2

def changeCount {s : ℕ} (p q : Draw s) : ℕ :=
  (Finset.univ.filter (fun j => p j≠q j)).card

def repairs {s : ℕ} (snap : List (Draw s) → Draw s) :
    (n : ℕ) → List (Draw s) → Input (Draw s) n → Input (Plan s) n → ℕ
  | 0, _, _, _ => 0
  | n+1, h, d, y => changeCount (snap h) y.1.1 + repairs snap n (d.1::h) d.2 y.2

theorem hit_requires_change {s : ℕ} (hs : 0<s) (α : ℝ) (ha : 0≤α) (hb : 2*α<(s:ℝ))
    (snap : List (Draw s) → Draw s) (n : ℕ) (h : List (Draw s))
    (d : Input (Draw s) n) (y : Input (Plan s) n) (ok : feasiblePass α n d y) :
    hits snap n h d ≤ repairs snap n h d y := by
  classical
  induction n generalizing h with
  | zero => rfl
  | succ n ih =>
    have htail := ih (d.1::h) d.2 y.2 ok.2.2
    unfold hits repairs
    apply Nat.add_le_add _ htail
    by_cases hhit : d.1=snap h
    · rw [if_pos hhit]
      by_cases hp : snap h=y.1.1
      · exfalso
        have hf := fail_at_own_draw hs α ha hb d.1 y.1.2 ok.1
        exact hf (by simpa only [← hp,← hhit] using ok.2.1)
      · obtain ⟨j,hj⟩ : ∃ j, snap h j≠y.1.1 j := by
          by_contra hn
          apply hp
          funext j
          by_contra hj
          exact hn ⟨j,hj⟩
        exact Finset.card_pos.mpr ⟨j,by simp [hj]⟩
    · rw [if_neg hhit]
      exact Nat.zero_le _

structure RepairPolicy (s n : ℕ) where
  snapshot : List (Draw s) → Draw s
  finish : Input (Draw s) n → Input (Plan s) n

def passWithin {s n : ℕ} (α : ℝ) (p : RepairPolicy s n) (r : ℕ) (d : Input (Draw s) n) : Prop :=
  feasiblePass α n d (p.finish d) ∧ repairs p.snapshot n [] d (p.finish d) ≤ r

noncomputable def repairedSuccess {E : Type*} [Fintype E] {s n : ℕ}
    (α : ℝ) (r : ℕ) (weights : E → ℝ) (p : E → RepairPolicy s n) (d : Input (Draw s) n) : ℝ := by
  classical
  exact ∑ e, weights e * (if passWithin α (p e) r d then 1 else 0)

theorem averaged_resilient_bound {E : Type*} [Fintype E] {s n : ℕ}
    (hs : 0<s) (α : ℝ) (ha : 0≤α) (hb : 2*α<(s:ℝ))
    (r : ℕ) (weights : E → ℝ) (hw : ∀ e, 0≤weights e) (ht : ∑ e, weights e=1)
    (p : E → RepairPolicy s n) :
    ∃ d : Input (Draw s) n, repairedSuccess α r weights p d ≤
      (tolerance (Fintype.card (Draw s)) n r : ℝ)/(Fintype.card (Draw s):ℝ)^n := by
  classical
  let N := Fintype.card (Draw s)
  have hN : 0<N := by change 0 < Fintype.card (Draw s); rw [card_draw]; exact pow_pos (Nat.mul_pos hs hs) _
  have hR : (0:ℝ)<N := by exact_mod_cast hN
  let B : ℝ := tolerance N n r
  let bound : ℝ := B/(N:ℝ)^n
  have hsum : (∑ d : Input (Draw s) n, repairedSuccess α r weights p d) ≤ B := by
    unfold repairedSuccess
    rw [Finset.sum_comm]
    conv_lhs => enter [2,e]; rw [← Finset.mul_sum]
    calc
      _ ≤ ∑ e, weights e * B := by
        apply Finset.sum_le_sum
        intro e _
        apply mul_le_mul_of_nonneg_left _ (hw e)
        have eq := congrArg (fun c : ℕ => (c:ℝ)) (count_tolerated (p e).snapshot n [] r)
        change (↑(∑ d : Input (Draw s) n, if hits (p e).snapshot n [] d≤r then (1:ℕ) else 0):ℝ)=B at eq
        push_cast at eq
        rw [← eq]
        apply Finset.sum_le_sum
        intro d _
        by_cases h : passWithin α (p e) r d
        · have hp := (hit_requires_change hs α ha hb _ n [] d _ h.1).trans h.2
          simp [h,hp]
        · simp [h]; split <;> norm_num
      _ = _ := by rw [← Finset.sum_mul,ht,one_mul]
  change ∃ d : Input (Draw s) n, repairedSuccess α r weights p d≤bound
  by_cases h : ∃ d : Input (Draw s) n, repairedSuccess α r weights p d≤bound
  · exact h
  · exfalso
    push_neg at h
    obtain ⟨d⟩ := Fintype.card_pos_iff.mp (by rw [cardInput]; exact pow_pos hN n :
      0 < Fintype.card (Input (Draw s) n))
    have hlt : (∑ _ : Input (Draw s) n, bound) <
        ∑ a : Input (Draw s) n, repairedSuccess α r weights p a := by
      apply Finset.sum_lt_sum (fun a _ => (h a).le)
      exact ⟨d,Finset.mem_univ _,h d⟩
    have he : (∑ _ : Input (Draw s) n, bound) = B := by
      simp only [Finset.sum_const,cardInput,Finset.card_univ,Nat.cast_pow,nsmul_eq_mul,bound]
      change (N:ℝ)^n*(B/(N:ℝ)^n)=B
      field_simp
    exact (not_lt_of_ge hsum) (he ▸ hlt)

end ObliviousChores
#print axioms ObliviousChores.hit_requires_change
#print axioms ObliviousChores.averaged_resilient_bound
