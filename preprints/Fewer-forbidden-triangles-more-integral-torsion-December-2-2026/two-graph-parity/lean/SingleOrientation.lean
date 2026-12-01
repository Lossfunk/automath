import LocalPresentation

noncomputable section
open scoped BigOperators
namespace SingleOrientation

variable {I G : Type*} [AddCommGroup G]

inductive EvenReach (E : I → I → Prop) (root : I) : I → Prop
  | start : EvenReach E root root
  | step {a b c : I} : EvenReach E root a → E a b → E b c → EvenReach E root c

theorem evenReach_eq {E : I → I → Prop} {z : I → G}
    (hz : ∀ a b, E a b → z a + z b = 0) {a b : I}
    (h : EvenReach E a b) : z a = z b := by
  induction h with
  | start => rfl
  | step _ hab hbc ih =>
    rw [ih]
    rename_i x y w hp
    have h₁ := hz x y hab
    have h₂ := hz y w hbc
    rw [add_comm] at h₁
    exact add_left_cancel (h₁.trans h₂.symm)

structure SignedBoard (I : Type*) where
  neighbour : I → Fin 4 → I
  gauge : I → Bool
  reverseSlot : I → Fin 4 → Fin 4
  reverse : ∀ a i, neighbour (neighbour a i) (reverseSlot a i) = a
  sign : ∀ a i, (TriangleLocal.pos i = TriangleLocal.pos (reverseSlot a i)) ↔
      gauge a ≠ gauge (neighbour a i)

def phase (g : Bool) (u : G) : G := if g then -u else u

theorem phase_self (g : Bool) (u : G) : phase g (phase g u) = u := by
  cases g <;> simp [phase]

theorem phase_zero (g : Bool) : phase g (0 : G) = 0 := by cases g <;> simp [phase]

theorem phase_two (g : Bool) {u : G} (h : u+u=0) : phase g u = u := by
  cases g
  · rfl
  · exact neg_eq_of_add_eq_zero_right h

structure RestrictedLaw (B : SignedBoard I) (choose : I → Option Bool)
    (G : Type*) [AddCommGroup G] where
  link : I → Bool → TriangleLocal.LinkLaw G
  omitted : ∀ a d, choose a ≠ some d → link a d = TriangleLocal.extendV (fun _ => 0)
  crossLaw : ∀ a i d e, (link a d).v i e =
      (link (B.neighbour a i) e).v (B.reverseSlot a i) d

variable {B : SignedBoard I} {choose : I → Option Bool}

def height (X : RestrictedLaw B choose G) (a : I) : G :=
  match choose a with
  | none => 0
  | some d => phase (B.gauge a) (X.link a d).banner

theorem missing_link (X : RestrictedLaw B choose G) {a : I} {i : Fin 4} {d e : Bool}
    (he : choose (B.neighbour a i) ≠ some e) : (X.link a d).v i e = 0 := by
  rw [X.crossLaw, X.omitted _ _ he]
  simp [TriangleLocal.extendV,TriangleLocal.allv]

theorem edge_sum (X : RestrictedLaw B choose G) (a : I) (i : Fin 4) :
    height X a + height X (B.neighbour a i) = 0 := by
  set b := B.neighbour a i with hb
  set j := B.reverseSlot a i with hj
  have hr : B.neighbour b j = a := B.reverse a i
  have hs := B.sign a i
  change (TriangleLocal.pos i = TriangleLocal.pos j ↔ B.gauge a ≠ B.gauge b) at hs
  have ha' (d : Bool) (h : choose b=none) : (X.link a d).banner=0 :=
    TriangleLocal.absent_pair_kills_banner _ i
      (missing_link X (a:=a) (i:=i) (d:=d) (e:=false) (by rw [← hb,h]; decide))
      (missing_link X (a:=a) (i:=i) (d:=d) (e:=true) (by rw [← hb,h]; decide))
  have hb' (d : Bool) (h : choose a=none) : (X.link b d).banner=0 :=
    TriangleLocal.absent_pair_kills_banner _ j
      (missing_link X (a:=b) (i:=j) (d:=d) (e:=false) (by rw [hr,h]; decide))
      (missing_link X (a:=b) (i:=j) (d:=d) (e:=true) (by rw [hr,h]; decide))
  rcases hA : choose a with _ | d
  · rcases hB : choose b with _ | e
    · simp [height,hA,hB]
    · simp [height,hA,hB,hb' e hA,phase_zero]
  · rcases hB : choose b with _ | e
    · simp [height,hA,hB,ha' d hB,phase_zero]
    · have h₁ := (X.link a d).both i
      have h₂ := (X.link b e).both j
      have noA : (X.link a d).v i (!e) = 0 :=
        missing_link X (by rw [← hb,hB]; cases e <;> decide)
      have noB : (X.link b e).v j (!d) = 0 :=
        missing_link X (by rw [hr,hA]; cases d <;> decide)
      have x₁ : (X.link a d).v i e = TriangleLocal.pos i • (X.link a d).banner := by
        cases e <;> simp_all
      have x₂ : (X.link b e).v j d = TriangleLocal.pos j • (X.link b e).banner := by
        cases d <;> simp_all
      have he : (X.link a d).v i e = (X.link b e).v j d := X.crossLaw a i d e
      rw [x₁,x₂] at he
      simp only [height,hA,hB]
      have hi : TriangleLocal.pos i = 1 ∨ TriangleLocal.pos i = -1 := by unfold TriangleLocal.pos; split <;> simp
      have hj : TriangleLocal.pos j = 1 ∨ TriangleLocal.pos j = -1 := by unfold TriangleLocal.pos; split <;> simp
      cases ga : B.gauge a <;> cases gb : B.gauge b <;>
        rcases hi with hi|hi <;> rcases hj with hj|hj <;>
        simp [ga,gb,hi,hj,phase] at hs he ⊢ <;>
        first | contradiction | (rw [he]; abel) | (rw [← he]; abel)


def Adjacency (B : SignedBoard I) (a b : I) : Prop := ∃ i, B.neighbour a i=b

def forwardCount (B : SignedBoard I) (choose : I→Option Bool) (a : I) : ℕ :=
  ∑ i, if choose (B.neighbour a i) = some false then 1 else 0

def good (B : SignedBoard I) (choose : I→Option Bool) : Prop :=
  (∀ a, choose a ≠ none) ∧ (∀ a, forwardCount B choose a % 2=0)

theorem scalar_parity (u : G) (hu : u+u=0) (n : ℕ) :
    n • u = (n%2) • u := by
  calc
    n • u = (2*(n/2)+n%2) • u := by congr 1; omega
    _ = (n%2) • u := by
      rw [add_nsmul,mul_nsmul,two_nsmul,hu,nsmul_zero,zero_add]

theorem pos_two (i : Fin 4) {u : G} (h : u+u=0) :
    TriangleLocal.pos i • u = u := by
  unfold TriangleLocal.pos
  split
  · exact one_zsmul u
  · rw [neg_one_zsmul]
    exact neg_eq_of_add_eq_zero_right h

theorem sum_count (u : G) (f : Fin 4 → ℕ) :
    (∑ i, f i • u) = (∑ i, f i) • u := by
  let k : ℕ →+ G := { toFun := fun n => n • u, map_zero' := zero_nsmul _, map_add' := fun x y => add_nsmul u x y }
  exact (map_sum k f Finset.univ).symm

variable (root : I) (connected : ∀ a, EvenReach (Adjacency B) root a)

include connected
theorem same_height (X : RestrictedLaw B choose G) (a : I) : height X a = height X root := by
  apply Eq.symm
  exact evenReach_eq (fun x y ⟨i,hi⟩ => hi ▸ edge_sum X x i) (connected a)

theorem two_height (X : RestrictedLaw B choose G) : height X root + height X root = 0 := by
  have h := edge_sum X root 0
  rwa [same_height root connected X (B.neighbour root 0)] at h

theorem local_formula (X : RestrictedLaw B choose G) (a : I) (d : Bool) (i : Fin 4) (e : Bool) :
    (X.link a d).v i e =
      if choose a = some d ∧ choose (B.neighbour a i) = some e then height X root else 0 := by
  by_cases ha : choose a=some d
  · by_cases hb : choose (B.neighbour a i)=some e
    · have hx : (X.link a d).banner = height X root := by
        have hh : phase (B.gauge a) (X.link a d).banner = height X root := by
          simpa [height,ha] using same_height root connected X a
        have ht := congrArg (phase (B.gauge a)) hh
        rwa [phase_self,phase_two _ (two_height root connected X)] at ht
      have hc : (X.link a d).v i (!e) = 0 :=
        missing_link X (by rw [hb]; cases e <;> decide)
      have h := (X.link a d).both i
      rw [hx,pos_two _ (two_height root connected X)] at h
      cases e <;> simp_all
    · simp [ha,hb,missing_link X hb]
  · rw [X.omitted a d ha]
    simp [ha,TriangleLocal.extendV,TriangleLocal.allv]

theorem height_vanishes (X : RestrictedLaw B choose G) (hbad : ¬ good B choose) :
    height X root = 0 := by
  by_cases hn : ∀ a, choose a ≠ none
  · have hp : ¬ ∀ a, forwardCount B choose a % 2=0 := by
      intro h
      exact hbad ⟨hn,h⟩
    push_neg at hp
    obtain ⟨a,ha⟩ := hp
    cases hd : choose a with
    | none => exact False.elim (hn a hd)
    | some d =>
      have h := (X.link a d).four
      simp only [local_formula root connected X,hd,true_and] at h
      have he : (∑ i : Fin 4, (if choose (B.neighbour a i) = some false then (1 : ℕ) else 0) •
          height X root) = 0 := by
        convert h using 1
        apply Finset.sum_congr rfl
        intro i _
        by_cases hh : choose (B.neighbour a i) = some false <;> simp [hh,zero_nsmul]
      rw [sum_count,← forwardCount,scalar_parity _ (two_height root connected X)] at he
      rw [show forwardCount B choose a % 2 = 1 by omega,one_nsmul] at he
      exact he
  · push_neg at hn
    obtain ⟨a,ha⟩ := hn
    rw [← same_height root connected X a]
    simp [height,ha]

omit connected
def fromTorsion (ok : good B choose) (u : G) (hu : u+u=0) :
    RestrictedLaw B choose G where
  link a d :=
    { v i e := if choose a = some d ∧ choose (B.neighbour a i) = some e then u else 0
      banner := if choose a = some d then u else 0
      both i := by
        rw [show TriangleLocal.pos i • (if choose a = some d then u else 0) =
          (if choose a = some d then u else 0) by split <;> simp_all [pos_two]]
        have hh := ok.1 (B.neighbour a i)
        cases h : choose (B.neighbour a i) with
        | none => exact False.elim (hh h)
        | some e => cases e <;> by_cases ha : choose a=some d <;> simp [h,ha]
      four := by
        by_cases ha : choose a=some d
        · simp only [ha,true_and]
          have he : ∀ i : Fin 4, (if choose (B.neighbour a i) = some false then u else 0) =
              (if choose (B.neighbour a i) = some false then (1:ℕ) else 0) • u := by
            intro i
            by_cases hh : choose (B.neighbour a i) = some false <;> simp [hh,zero_nsmul]
          simp_rw [he]
          rw [sum_count,← forwardCount,scalar_parity _ hu,ok.2 a,zero_nsmul]
        · simp [ha] }
  omitted a d ha := by
    apply TriangleLocal.link_ext
    · funext i e
      simp [ha,TriangleLocal.extendV,TriangleLocal.allv]
    · simp [ha,TriangleLocal.extendV]
  crossLaw a i d e := by simp [B.reverse, and_comm]

theorem reconstructed_height (ok : good B choose) (u : G) (hu : u+u=0) :
    height (fromTorsion ok u hu) root = u := by
  cases h : choose root with
  | none => exact False.elim (ok.1 root h)
  | some d => simp [height,h,fromTorsion,phase_two _ hu]

end SingleOrientation
#print axioms SingleOrientation.edge_sum
#print axioms SingleOrientation.height_vanishes
#print axioms SingleOrientation.reconstructed_height
