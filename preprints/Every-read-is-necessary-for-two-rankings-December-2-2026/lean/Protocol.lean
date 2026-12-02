import Frontier
import Mathlib.Data.Finset.Max

namespace TwoLists
variable {n : ℕ}

instance (k : ℕ) (r : Rank n) : Decidable (known k r) := inferInstanceAs
  (Decidable (r.val < k ∨ n+1 ≤ k))

def front (d r : Rank n) : Rank n := if known d.val r then r else d

theorem front_le (d r : Rank n) : front d r ≤ r := by
  unfold front
  split
  · exact le_rfl
  · rename_i h
    change d.val ≤ r.val
    unfold known at h
    omega

theorem not_known_depth {d r : Rank n} (h : ¬known d.val r) : d.val < n+1 := by
  unfold known at h
  omega

theorem not_known_le {d r : Rank n} (h : ¬known d.val r) : d ≤ r := by
  change d.val ≤ r.val
  unfold known at h
  omega

def optimistic (s : Scores n) (p : Profile n) (d e : Rank n) (c : Rank n) : ℕ :=
  s.joint (front d (p.left c)) (front e (p.right c))

theorem optimism (s : Scores n) (p : Profile n) (d e c : Rank n) :
    optimistic s p d e c ≤ cost s p c :=
  le_trans ((s.strictLeft _).monotone (front_le _ _)) ((s.strictRight _).monotone (front_le _ _))

def scoreSet (v : Rank n → ℕ) : Finset ℕ := Finset.univ.image v

theorem score_nonempty (v : Rank n → ℕ) : (scoreSet v).Nonempty :=
  ⟨v 0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩

def best (v : Rank n → ℕ) : ℕ := (scoreSet v).min' (score_nonempty v)

theorem best_le (v : Rank n → ℕ) (c : Rank n) : best v ≤ v c :=
  Finset.min'_le _ _ (Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩)

theorem best_attained (v : Rank n → ℕ) : ∃ c, v c = best v := by
  have h := (scoreSet v).min'_mem (score_nonempty v)
  obtain ⟨c,_,hc⟩ := Finset.mem_image.mp h
  exact ⟨c,hc⟩

def Full (p : Profile n) (d e c : Rank n) :=
  known d.val (p.left c) ∧ known e.val (p.right c)

instance (p : Profile n) (d e c : Rank n) : Decidable (Full p d e c) := inferInstanceAs
  (Decidable (known d.val (p.left c) ∧ known e.val (p.right c)))

def needs (s : Scores n) (p : Profile n) (d e c : Rank n) : Bool :=
  decide (optimistic s p d e c = best (optimistic s p d e)) && !decide (Full p d e c)

def pick (s : Scores n) (p : Profile n) (d e : Rank n) : Option (Rank n) :=
  (List.finRange (n+2)).find? (needs s p d e)

theorem pick_some {s : Scores n} {p : Profile n} {d e c : Rank n}
    (h : pick s p d e = some c) :
    optimistic s p d e c = best (optimistic s p d e) ∧ ¬Full p d e c := by
  simpa [needs] using List.find?_some h

theorem pick_none {s : Scores n} {p : Profile n} {d e : Rank n}
    (h : pick s p d e = none) :
    ∀ c, optimistic s p d e c = best (optimistic s p d e) → Full p d e c := by
  intro c hc
  have nh := List.find?_eq_none.mp h c (List.mem_finRange c)
  simpa [needs,hc] using nh

theorem known_iff_of_agree {A B : Rank n ≃ Rank n} {d : ℕ}
    (h : ∀ c, known d (A c) → B c = A c) (c : Rank n) :
    known d (A c) ↔ known d (B c) := by
  constructor
  · intro hc
    simpa [h c hc] using hc
  · intro hc
    let a := A.symm (B c)
    have ha : A a = B c := by simp [a]
    have hk : known d (A a) := ha ▸ hc
    have hac : a = c := B.injective (Eq.trans (h a hk) ha)
    simpa [hac] using hk

theorem observation_front {d : Rank n} {A B : Rank n ≃ Rank n}
    (h : ∀ c, known d.val (A c) → B c = A c) (c : Rank n) :
    front d (B c) = front d (A c) := by
  by_cases hc : known d.val (A c)
  · rw [h c hc]
  · have hh : ¬known d.val (B c) := fun hq => hc ((known_iff_of_agree h c).2 hq)
    simp [front, hc, hh]

theorem observations {s : Scores n} {p q : Profile n} {d e : Rank n} (h : Agree p q d.val e.val) :
    optimistic s q d e = optimistic s p d e ∧ ∀ c, Full q d e c ↔ Full p d e c := by
  constructor
  · funext c
    simp [optimistic, observation_front h.1, observation_front h.2]
  · intro c
    simp [Full, ←known_iff_of_agree h.1 c, ←known_iff_of_agree h.2 c]

theorem winners_at_stop {s : Scores n} {p : Profile n} {d e : Rank n}
    (hh : pick s p d e = none) (c : Rank n) :
    Wins s p c ↔ optimistic s p d e c = best (optimistic s p d e) := by
  let V := optimistic s p d e
  obtain ⟨a, ha⟩ := best_attained V
  have fa := pick_none hh a ha
  have ca : cost s p a = best V := by
    simpa [V,optimistic,front,fa.1,fa.2,cost] using ha
  constructor
  · intro w
    have h1 := best_le V c
    have h2 := optimism s p d e c
    have h3 := w a
    change V c ≤ cost s p c at h2
    change V c = best V
    omega
  · intro h
    have fc := pick_none hh c h
    have cc : cost s p c = best V := by
      simpa [V,optimistic,front,fc.1,fc.2,cost] using h
    intro b
    rw [cc]
    exact le_trans (best_le V b) (optimism s p d e b)

theorem pick_depends_on_observations {s : Scores n} {p q : Profile n} {d e : Rank n}
    (h : Agree p q d.val e.val) : pick s p d e = pick s q d e := by
  obtain ⟨ho,hf⟩ := observations (s:=s) (d:=d) (e:=e) h
  have eqn : needs s p d e = needs s q d e := by
    funext c
    simp [needs, ho, hf c]
  simp [pick, eqn]

theorem cert_at_stop {s : Scores n} {p : Profile n} {d e : Rank n}
    (hh : pick s p d e = none) : Cert s p d.val e.val := by
  intro q hq c
  have hq0 : pick s q d e = none := (pick_depends_on_observations hq).symm.trans hh
  rw [winners_at_stop hq0, winners_at_stop hh, (observations hq).1]

#print axioms cert_at_stop
end TwoLists
