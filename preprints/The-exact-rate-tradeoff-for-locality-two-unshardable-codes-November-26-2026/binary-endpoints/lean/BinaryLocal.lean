import ZeroRedundancy
import Mathlib.Data.Fintype.EquivFin

open Finset
namespace Unshardable
variable {M : Type*} [Fintype M] [DecidableEq M]

def codeInv (C : (M→Bool) ≃ (M→Bool)) (S : Finset M) (i : M) : Prop :=
  ∀ x y, (∀ j∈S,x j=y j) → C.symm x i=C.symm y i

lemma codeInv_iff (C : (M→Bool) ≃ (M→Bool)) (S : Finset M) (i : M) :
    codeInv C S i ↔ Determines (C : (M→Bool) → (M→Bool)) S i := by
  constructor
  · intro h x y he
    simpa using h (C x) (C y) he
  · intro h x y he
    exact h (C.symm x) (C.symm y) (fun j hj => by simpa using he j hj)

lemma cannot_freeze_two (C : (M→Bool) ≃ (M→Bool)) (i u v : M) (huv : u≠v)
    (b p q : Bool)
    (h : ∀ x : M→Bool, C.symm x i=b → x u=p ∧ x v=q) : False := by
  classical
  let J := (Finset.univ : Finset M).erase i
  let S := ((Finset.univ : Finset M).erase u).erase v
  let ext : (J→Bool) → M → Bool := fun y j => if hj : j∈J then y ⟨j,hj⟩ else b
  let F : (J→Bool) → (S→Bool) := fun y w => C (ext y) w.val
  have hev (y : J→Bool) : (C (ext y) u=p) ∧ (C (ext y) v=q) :=
    h (C (ext y)) (by rw [C.symm_apply_apply]; simp [ext,J])
  have hf : Function.Injective F := by
    intro x y he
    have hw : C (ext x)=C (ext y) := by
      funext w
      by_cases hu : w=u
      · subst w; exact (hev x).1.trans (hev y).1.symm
      · by_cases hv : w=v
        · subst w; exact (hev x).2.trans (hev y).2.symm
        · exact congrFun he ⟨w,by simp [S,hu,hv]⟩
    have hxy := C.injective hw
    funext j
    have Hj := congrFun hxy j.val
    simpa [ext,j.property] using Hj
  have hcard := Fintype.card_le_of_injective F hf
  have hj : J.card=Fintype.card M-1 := by simp [J]
  have hs : S.card=Fintype.card M-1-1 := by
    rw [show S=(Finset.univ.erase u).erase v from rfl,Finset.card_erase_of_mem (by simp [Ne.symm huv])]
    simp
  have hM : 2≤Fintype.card M := by
    have H : ({u,v} : Finset M).card≤Fintype.card M := Finset.card_le_univ _
    simpa [Finset.card_pair huv] using H
  simp only [Fintype.card_fun,Fintype.card_coe,Fintype.card_bool,hj,hs] at hcard
  exact (not_lt_of_ge hcard) (Nat.pow_lt_pow_right (by decide) (by omega))

def truth (a b c d : Bool) (x y : Bool) : Bool :=
  if x then (if y then d else c) else (if y then b else a)

lemma truth_choices : ∀ a b c d : Bool,
    (∃ p q : Bool, ∀ x y : Bool, truth a b c d x y=truth a b c d p q → x=p ∧ y=q) ∨
    (∀ x y : Bool, truth a b c d (!x) (!y)=truth a b c d x y) ∨
    (∀ x y : Bool, truth a b c d x y=truth a b c d x false) ∨
    (∀ x y : Bool, truth a b c d x y=truth a b c d false y) := by
  decide

lemma local_binary_pair (C : (M→Bool) ≃ (M→Bool)) (i u v : M) (huv : u≠v)
    (h : codeInv C {u,v} i) :
    (∀ x : M→Bool, C.symm (fun j => !(x j)) i=C.symm x i) ∨
    codeInv C {u} i ∨ codeInv C {v} i := by
  let g (x y : Bool) : Bool :=
    C.symm (fun j => if j=u then x else if j=v then y else false) i
  have hg (x : M→Bool) : C.symm x i=g (x u) (x v) := by
    apply h
    intro j hj
    rcases Finset.mem_insert.mp hj with hju|hjv
    · subst j; simp
    · have H := Finset.mem_singleton.mp hjv
      subst j
      simp [Ne.symm huv]
  let f := truth (g false false) (g false true) (g true false) (g true true)
  have hf (x y : Bool) : f x y=g x y := by cases x <;> cases y <;> rfl
  rcases truth_choices (g false false) (g false true) (g true false) (g true true) with
    ⟨p,q,h⟩ | h | h | h
  · exfalso
    apply cannot_freeze_two C i u v huv (g p q) p q
    intro x hx
    apply h (x u) (x v)
    change f (x u) (x v)=f p q
    rw [hf,hf,← hg,hx]
  · left
    intro x
    rw [hg,hg]
    change g (!(x u)) (!(x v))=g (x u) (x v)
    simpa only [← hf] using h (x u) (x v)
  · right; left
    intro x y he
    rw [hg,hg,← hf,← hf]
    dsimp only [f]
    rw [h (x u) (x v),h (y u) (y v),he u (Finset.mem_singleton_self _)]
  · right; right
    intro x y he
    rw [hg,hg,← hf,← hf]
    dsimp only [f]
    rw [h (x u) (x v),h (y u) (y v),he v (Finset.mem_singleton_self _)]

lemma choose_binary_supports (C : (M→Bool) ≃ (M→Bool)) (hl : LocalityTwo (C : (M→Bool) → (M→Bool))) :
    ∃ D : M → Finset M, (∀ i, (D i).Nonempty) ∧ (∀ i, (D i).card≤2) ∧
      (∀ i, codeInv C (D i) i) ∧
      ∀ i, (D i).card=2 → ∀ x : M→Bool, C.symm (fun j => !(x j)) i=C.symm x i := by
  classical
  have H (i : M) : ∃ S : Finset M, S.Nonempty ∧ S.card≤2 ∧ codeInv C S i ∧
      (S.card=2 → ∀ x : M→Bool, C.symm (fun j => !(x j)) i=C.symm x i) := by
    by_cases hs : ∃ u, codeInv C {u} i
    · obtain ⟨u,hu⟩ := hs
      exact ⟨{u},Finset.singleton_nonempty _,by simp,hu,by simp⟩
    · obtain ⟨S,hS,h⟩ := hl i
      have hn := each_recovery_set_nonempty (C : (M→Bool) → (M→Bool)) (by simp) i S h
      have hc : S.card=2 := by
        have hpos := Finset.card_pos.mpr hn
        by_contra h'
        obtain ⟨u,hu⟩ := Finset.card_eq_one.mp (by omega : S.card=1)
        apply hs
        refine ⟨u,(codeInv_iff C {u} i).mpr ?_⟩
        rwa [hu] at h
      obtain ⟨u,v,huv,rfl⟩ := Finset.card_eq_two.mp hc
      have hInv := (codeInv_iff C {u,v} i).mpr h
      rcases local_binary_pair C i u v huv hInv with hf|hu|hv
      · exact ⟨{u,v},hn,hS,hInv,fun _ => hf⟩
      · exact (hs ⟨u,hu⟩).elim
      · exact (hs ⟨v,hv⟩).elim
  choose D hNE hsize hloc hflip using H
  exact ⟨D,hNE,hsize,hloc,hflip⟩

#print axioms choose_binary_supports
end Unshardable
