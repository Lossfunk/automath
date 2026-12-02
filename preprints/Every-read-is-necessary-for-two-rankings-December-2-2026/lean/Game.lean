import Protocol

namespace TwoLists
variable {n : ℕ}

def chooseLeft (p : Profile n) (d e c : Rank n) : Bool :=
  !decide (known d.val (p.left c)) &&
    (decide (known e.val (p.right c)) || decide (d ≤ e))

theorem choose_left_elim {p : Profile n} {d e c : Rank n} (h : chooseLeft p d e c = true) :
    ¬known d.val (p.left c) ∧ (known e.val (p.right c) ∨ d ≤ e) := by
  simpa [chooseLeft] using h

theorem choose_right_elim {p : Profile n} {d e c : Rank n} (hf : ¬Full p d e c)
    (h : chooseLeft p d e c = false) :
    ¬known e.val (p.right c) ∧ (known d.val (p.left c) ∨ e ≤ d) := by
  by_cases hl : known d.val (p.left c)
  · exact ⟨fun he => hf ⟨hl,he⟩, Or.inl hl⟩
  · have nh : ¬known e.val (p.right c) ∧ ¬d ≤ e := by
      simpa [chooseLeft,hl] using h
    exact ⟨nh.1,Or.inr (le_of_lt (lt_of_not_ge nh.2))⟩

theorem move_left {s : Scores n} {p : Profile n} {d e c : Rank n}
    (h : pick s p d e = some c) (hl : chooseLeft p d e c = true) :
    d.val < n+1 ∧ ∀ k j, Cert s p k j → d.val < k := by
  obtain ⟨hc,mode⟩ := choose_left_elim hl
  have hd := not_known_depth hc
  refine ⟨hd,?_⟩
  intro k j cert
  obtain ⟨w,hw0⟩ := best_attained (cost s p)
  have hw : Wins s p w := fun a => hw0 ▸ best_le (cost s p) a
  have sm : optimistic s p d e c ≤ cost s p w :=
    le_trans ((pick_some h).1 ▸ best_le (optimistic s p d e) w) (optimism s p d e w)
  by_cases he : known e.val (p.right c)
  · exact forced_left s p k j w c d cert hw hd (not_known_le hc) (by
      simpa [optimistic,front,hc,he] using sm)
  · exact forced_balanced_left s p k j w d e cert hw hd (mode.resolve_left he) (by
      simpa [optimistic,front,hc,he] using sm)

theorem move_right {s : Scores n} {p : Profile n} {d e c : Rank n}
    (h : pick s p d e = some c) (hl : chooseLeft p d e c = false) :
    e.val < n+1 ∧ ∀ k j, Cert s p k j → e.val < j := by
  obtain ⟨hc,mode⟩ := choose_right_elim (pick_some h).2 hl
  have he := not_known_depth hc
  refine ⟨he,?_⟩
  intro k j cert
  obtain ⟨w,hw0⟩ := best_attained (cost s p)
  have hw : Wins s p w := fun a => hw0 ▸ best_le (cost s p) a
  have sm : optimistic s p d e c ≤ cost s p w :=
    le_trans ((pick_some h).1 ▸ best_le (optimistic s p d e) w) (optimism s p d e w)
  by_cases hd : known d.val (p.left c)
  · exact forced_right s p k j w c e cert hw he (not_known_le hc) (by
      simpa [optimistic,front,hc,hd] using sm)
  · exact forced_balanced_right s p k j w d e cert hw he (mode.resolve_left hd) (by
      simpa [optimistic,front,hc,hd] using sm)

theorem choose_depends_on_observations {p q : Profile n} {d e c : Rank n}
    (h : Agree p q d.val e.val) : chooseLeft p d e c = chooseLeft q d e c := by
  simp [chooseLeft, ←known_iff_of_agree h.1 c, ←known_iff_of_agree h.2 c]

def adv (d : Rank n) (h : d.val < n+1) : Rank n :=
  ⟨d.val+1, by omega⟩

def scan (s : Scores n) (p : Profile n) (d e : Rank n) : Rank n × Rank n :=
  match h : pick s p d e with
  | none => (d,e)
  | some c =>
    if hl : chooseLeft p d e c = true then
      scan s p (adv d (move_left h hl).1) e
    else
      scan s p d (adv e (move_right h (by simpa using hl)).1)
termination_by 2*(n+1)-d.val-e.val
decreasing_by
  · have _hL := (move_left h hl).1
    have _hE := e.isLt
    unfold adv
    simp only
    omega
  · have _hR := (move_right h (by simpa using hl)).1
    have _hD := d.isLt
    unfold adv
    simp only
    omega

theorem scan_spec (s : Scores n) (p : Profile n) (d e : Rank n) :
    let r := scan s p d e
    pick s p r.1 r.2 = none ∧ Cert s p r.1.val r.2.val ∧
    ∀ k j, Cert s p k j → d.val ≤ k → e.val ≤ j → r.1.val ≤ k ∧ r.2.val ≤ j := by
  rw [scan]
  split
  · rename_i h
    exact ⟨h,cert_at_stop h,fun _ _ _ a b => ⟨a,b⟩⟩
  · rename_i c h
    split
    · rename_i hl
      have hm := move_left h hl
      obtain ⟨ht,hc,hcmp⟩ := scan_spec s p (adv d hm.1) e
      exact ⟨ht,hc,fun k j hk _ hj => hcmp k j hk (hm.2 k j hk) hj⟩
    · rename_i hn
      have hr : chooseLeft p d e c = false := by simpa using hn
      have hm := move_right h hr
      obtain ⟨ht,hc,hcmp⟩ := scan_spec s p d (adv e hm.1)
      exact ⟨ht,hc,fun k j hk hd _ => hcmp k j hk hd (hm.2 k j hk)⟩
termination_by 2*(n+1)-d.val-e.val
decreasing_by
  · have _hL := hm.1
    have _hE := e.isLt
    unfold adv
    simp only
    omega
  · have _hR := hm.1
    have _hD := d.isLt
    unfold adv
    simp only
    omega

def exactScan (s : Scores n) (p : Profile n) := scan s p 0 0

theorem exact_optimal (s : Scores n) (p : Profile n) :
    let r := exactScan s p
    Cert s p r.1.val r.2.val ∧
      ∀ k j, Cert s p k j → r.1.val ≤ k ∧ r.2.val ≤ j := by
  obtain ⟨_,hc,hm⟩ := scan_spec s p 0 0
  exact ⟨hc,fun k j h => hm k j h (Nat.zero_le _) (Nat.zero_le _)⟩

def solve (s : Scores n) (p : Profile n) : Finset (Rank n) :=
  let r := exactScan s p
  Finset.univ.filter (fun c => optimistic s p r.1 r.2 c = best (optimistic s p r.1 r.2))

theorem solve_correct (s : Scores n) (p : Profile n) (c : Rank n) :
    c ∈ solve s p ↔ Wins s p c := by
  have h := (scan_spec s p 0 0).1
  simp only [solve, Finset.mem_filter, Finset.mem_univ, true_and]
  exact (winners_at_stop h c).symm

theorem cost_optimal (s : Scores n) (p : Profile n) (charge : ℕ → ℕ → ℕ)
    (hc : ∀ {a b c d : ℕ}, a ≤ c → b ≤ d → charge a b ≤ charge c d)
    {k j : ℕ} (h : Cert s p k j) :
    charge (exactScan s p).1.val (exactScan s p).2.val ≤ charge k j := by
  obtain ⟨x,y⟩ := (exact_optimal s p).2 k j h
  exact hc x y

def borda (n : ℕ) : Scores n where
  joint l r := l.val + r.val
  strictLeft r := fun _ _ h => Nat.add_lt_add_right h r.val
  strictRight l := fun _ _ h => Nat.add_lt_add_left h l.val
  balanced := by simp

def concordance (n : ℕ) : Scores n where
  joint l r := l.val + r.val + min l.val r.val
  strictLeft r := by
    intro a b h
    have hh : a.val < b.val := h
    have hmin : min a.val r.val ≤ min b.val r.val := min_le_min_right _ hh.le
    change a.val+r.val+min a.val r.val < b.val+r.val+min b.val r.val
    omega
  strictRight l := by
    intro a b h
    have hh : a.val < b.val := h
    have hmin : min l.val a.val ≤ min l.val b.val := min_le_min_left _ hh.le
    change l.val+a.val+min l.val a.val < l.val+b.val+min l.val b.val
    omega
  balanced := by simp

#print axioms exact_optimal
#print axioms solve_correct
#print axioms cost_optimal
#print axioms pick_depends_on_observations
#print axioms choose_depends_on_observations
end TwoLists
