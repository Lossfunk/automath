import Marker

open Finset
open scoped BigOperators
namespace Unshardable
variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]

def LocalityAt (C : (V→A) → V→A) (l : ℕ) : Prop :=
  ∀ i, ∃ D : Finset V, D.card≤l ∧ Determines C D i

def touches (D : V→Finset V) (v : V) : Finset V := univ.filter (fun i => v∈D i)

theorem unit_general_upper (C : (V→A) → V→A) (hA : 1<Fintype.card A)
    (hV : 0<Fintype.card V) (l s : ℕ) (hL : LocalityAt C l) (hS : GapAt C s) :
    s≤l := by
  classical
  choose D hc hd using hL
  have he : ∑ v, (touches D v).card = ∑ i, (D i).card := by
    unfold touches
    have hL (v : V) : (univ.filter (fun i => v∈D i)).card = ∑ i : V, if v∈D i then 1 else 0 := by
      rw [← Finset.sum_filter]; simp
    have hR (i : V) : (D i).card = ∑ v : V, if v∈D i then 1 else 0 := by
      rw [← Finset.sum_filter]; simp
    simp_rw [hL,hR]
    rw [Finset.sum_comm]
  have hb : ∑ i, (D i).card ≤ Fintype.card V*l := by
    calc
      _ ≤ ∑ _i : V, l := Finset.sum_le_sum (fun i _ => hc i)
      _ = _ := by simp
  obtain ⟨v,hv⟩ : ∃ v, (touches D v).card≤l := by
    by_contra! ha
    have H : Fintype.card V*(l+1) ≤ ∑ v, (touches D v).card := by
      calc
        _ = ∑ _v : V, (l+1) := by simp
        _ ≤ _ := Finset.sum_le_sum (fun v _ => ha v)
    rw [he] at H
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self l) hV)) (H.trans hb)
  let T := (univ : Finset V).erase v
  have hT : T.card=Fintype.card V-1 := by simp [T]
  have hsub : univ \ touches D v ⊆ determined C T := by
    intro i hi
    have hvD : v∉D i := by simpa [touches] using (Finset.mem_sdiff.mp hi).2
    apply (mem_determined C T i).mpr
    apply determines_mono C ?_ i (hd i)
    intro u hu
    exact Finset.mem_erase.mpr ⟨fun h => hvD (h ▸ hu),Finset.mem_univ _⟩
  have hdet := Finset.card_le_card hsub
  rw [Finset.card_sdiff (Finset.subset_univ _),Finset.card_univ] at hdet
  have hCap := determined_card_le C T hA
  have hs := hS T (by omega)
  omega

def windowCode (z o m : A) (W : V→Finset V) (x : V→A) (i : V) : A :=
  if (∃ j ∈ (W i).erase i, x j=m) then Equiv.swap z o (x i) else x i

lemma window_test (z o m : A) (hz : m≠z) (ho : m≠o)
    (W : V→Finset V) (x : V→A) (i : V) :
    windowCode z o m W x i=m ↔ x i=m := by
  classical
  have h := Equiv.swap_apply_of_ne_of_ne hz ho
  by_cases H : ∃ j ∈ (W i).erase i, x j=m
  · unfold windowCode
    rw [if_pos H]
    calc
      _ ↔ (Equiv.swap z o) (x i)=(Equiv.swap z o) m := by rw [h]
      _ ↔ _ := (Equiv.swap z o).injective.eq_iff
  · unfold windowCode; rw [if_neg H]

lemma window_involutive (z o m : A) (hz : m≠z) (ho : m≠o) (W : V→Finset V) :
    Function.Involutive (windowCode z o m W) := by
  intro x
  funext i
  have h : (∃ j ∈ (W i).erase i, windowCode z o m W x j=m) ↔
      ∃ j ∈ (W i).erase i, x j=m := by
    simp only [window_test z o m hz ho]
  by_cases hx : ∃ j ∈ (W i).erase i, x j=m
  · rw [windowCode,if_pos (h.mpr hx),windowCode,if_pos hx]
    exact Equiv.swap_apply_self _ _ _
  · rw [windowCode,if_neg (fun hh => hx (h.mp hh)),windowCode,if_neg hx]

lemma window_det (z o m : A) (hzo : z≠o) (hz : m≠z) (ho : m≠o)
    (W : V→Finset V) (i : V) (hi : i∈W i) (T : Finset V) :
    Determines (windowCode z o m W) T i ↔ W i ⊆ T := by
  classical
  let C := windowCode z o m W
  have hv : Function.Involutive C := window_involutive z o m hz ho W
  change Determines C T i ↔ _
  constructor
  · intro h j hj
    by_cases ht : j∈T
    · exact ht
    exfalso
    let x : V→A := fun _ => z
    let b := if j=i then o else m
    let y := Function.update x j b
    have obs : C x i=C y i := by
      apply h (C x) (C y)
      intro v hv'
      rw [hv x,hv y]
      have hne : v≠j := fun he => ht (he ▸ hv')
      simp [y,Function.update_of_ne hne]
    have hx : ¬(∃ v ∈ (W i).erase i, x v=m) := by simp [x,Ne.symm hz]
    have Left : C x i = z := if_neg hx
    by_cases he : j=i
    · subst j
      have hy : ¬∃ v ∈ (W i).erase i, y v=m := by
        intro ⟨v,hv,he⟩
        have hne := (Finset.mem_erase.mp hv).1
        exact hz (by simpa [y,x,Function.update_of_ne hne] using he.symm)
      have Right : C y i=o := by
        change (if (∃ v ∈ (W i).erase i, y v=m) then _ else _)=o
        rw [if_neg hy]
        simp [y,b]
      exact hzo (Left.symm.trans (obs.trans Right))
    · have hy : ∃ v ∈ (W i).erase i, y v=m :=
        ⟨j,Finset.mem_erase.mpr ⟨he,hj⟩,by simp [y,b,he]⟩
      have Right : C y i=o := by
        change (if (∃ v ∈ (W i).erase i, y v=m) then _ else _)=o
        rw [if_pos hy]
        simp [y,x,Function.update_of_ne (Ne.symm he)]
      exact hzo (Left.symm.trans (obs.trans Right))
  · intro h x y he
    have hp : (∃ j ∈ (W i).erase i, C x j=m) ↔ ∃ j ∈ (W i).erase i, C y j=m := by
      apply exists_congr
      intro j
      constructor <;> rintro ⟨hj,hj'⟩ <;> refine ⟨hj,?_⟩
      · rwa [← he j (h (Finset.mem_erase.mp hj).2)]
      · rwa [he j (h (Finset.mem_erase.mp hj).2)]
    have hh : C (C x) i=C (C y) i := by
      change (if (∃ j ∈ (W i).erase i, C x j=m) then _ else _) =
        (if (∃ j ∈ (W i).erase i, C y j=m) then _ else _)
      by_cases hq : ∃ j ∈ (W i).erase i, C x j=m
      · rw [if_pos hq, if_pos (hp.mp hq), he i (h hi)]
      · rw [if_neg hq, if_neg (fun hn => hq (hp.mpr hn)), he i (h hi)]
    simpa only [hv x,hv y] using hh

#print axioms unit_general_upper
#print axioms window_det
end Unshardable
