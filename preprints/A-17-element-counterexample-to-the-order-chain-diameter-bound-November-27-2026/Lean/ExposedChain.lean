import ExposedOrder
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto
namespace StanleyGraph
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem different_iff {A B : Set Band} {x : Band} (hx : x∈difference A B) :
    (x∈B ↔ x∉A) := by
  rcases hx with ⟨ha,hb⟩|⟨hb,ha⟩
  · exact ⟨fun h => (hb h).elim,fun h => (h ha).elim⟩
  · exact ⟨fun _ => ha,fun _ => hb⟩
private theorem same_iff {A B : Set Band} {x : Band} (hx : x∉difference A B) :
    (x∈A ↔ x∈B) := by
  classical
  by_cases hA : x∈A <;> by_cases hB : x∈B <;> simp_all [difference]
private theorem opposite {A B : Set Band} (ha : anti A) (hb : anti B)
    {x y : Band} (hx : x∈difference A B) (hy : y∈difference A B)
    (he : adj x y) : (x∈A ↔ y∉A) := by
  classical
  refine ⟨fun hx hy => ha hx hy he,?_⟩
  intro hny
  by_contra hnx
  exact hb ((different_iff hx).mpr hnx) ((different_iff hy).mpr hny) he
private theorem indicator_membership {A B : Set Band} {x : Band}
    (h : indic A x=indic B x) : (x∈A ↔ x∈B) := by
  classical
  by_cases ha : x∈A <;> by_cases hb : x∈B <;> simp_all [indic]
private theorem no_adjacent_sum {C : Set Band} (hC : anti C) {x y : Band}
    (he : adj x y) : indic C x+indic C y ≤ 1 := by
  classical
  by_cases hx : x∈C <;> by_cases hy : y∈C
  · exact False.elim (hC hx hy he)
  all_goals simp [indic,hx,hy]
private theorem pair_indicator {C : Set Band} {x y : Band}
    (h : x∈C ↔ y∉C) : indic C x+indic C y=1 := by
  classical
  by_cases hx : x∈C <;> by_cases hy : y∈C <;> simp_all [indic]
private theorem indicator_pair {C : Set Band} {x y : Band}
    (h : indic C x+indic C y=1) : (x∈C ↔ y∉C) := by
  classical
  by_cases hx : x∈C <;> by_cases hy : y∈C <;> simp_all [indic,show (1:ℝ)+1≠1 by linarith]

theorem chain_is_exposed {A B : Set Band} (e : chainEdge A B) : exposed anti A B := by
  classical
  obtain ⟨hA,hB,hn,hconn⟩ := e
  let D := difference A B
  have hne : A≠B := by
    intro heq
    obtain ⟨x,hx⟩ := hn
    rw [heq] at hx
    exact hx.elim (fun h => h.2 h.1) (fun h => h.2 h.1)
  let proj (x : Band) : (Band→ℝ) →ₗ[ℝ] ℝ := LinearMap.proj x
  let fam : Band ⊕ (Band×Band) → ((Band→ℝ) →ₗ[ℝ] ℝ) :=
    fun w => match w with
    | .inl x => if x∈D then 0 else if x∈A then proj x else -proj x
    | .inr (x,y) => if localAdj D x y then proj x+proj y else 0
  let total := ∑ w : Band ⊕ (Band×Band), fam w
  have hmax (C : Set Band) (hC : anti C) (w : Band ⊕ (Band×Band)) :
      fam w (indic C)≤fam w (indic A) := by
    rcases w with x|⟨x,y⟩
    · simp only [fam]
      by_cases hd : x∈D <;> simp only [hd,if_true,if_false,LinearMap.zero_apply,le_refl]
      dsimp [proj]
      by_cases ha : x∈A <;> by_cases hc : x∈C <;> simp [indic,ha,hc]
    · simp only [fam]
      by_cases he : localAdj D x y
      · simp only [he,if_true,LinearMap.add_apply,proj,LinearMap.proj_apply]
        rw [pair_indicator (opposite hA hB he.1 he.2.1 he.2.2)]
        exact no_adjacent_sum hC he.2.2
      · simp [he]
  have hsame (w : Band ⊕ (Band×Band)) : fam w (indic A)=fam w (indic B) := by
    rcases w with x|⟨x,y⟩
    · simp only [fam]
      by_cases hd : x∈D
      · simp [hd]
      · have h := same_iff hd
        by_cases ha : x∈A
        · simp [hd,ha,h.mp ha,proj,indic]
        · have hb : x∉B := fun hb => ha (h.mpr hb)
          simp [hd,ha,hb,proj,indic]
    · simp only [fam]
      by_cases he : localAdj D x y
      · simp only [he,if_true,LinearMap.add_apply,proj,LinearMap.proj_apply]
        rw [pair_indicator (opposite hA hB he.1 he.2.1 he.2.2)]
        have ox : x∈difference B A := (diff_symm A B) ▸ he.1
        have oy : y∈difference B A := (diff_symm A B) ▸ he.2.1
        rw [pair_indicator (opposite hB hA ox oy he.2.2)]
      · simp [he]
  have hclass (C : Set Band) (eq : ∀ w, fam w (indic C)=fam w (indic A)) : C=A ∨ C=B := by
    have hout (x : Band) (hx : x∉D) : (x∈C ↔ x∈A) := by
      have h := eq (.inl x)
      simp only [fam,hx,if_false] at h
      by_cases ha : x∈A
      · exact indicator_membership (by simpa [ha,proj] using h)
      · exact indicator_membership (by simpa [ha,proj] using h)
    have flip (x y : Band) (hxy : localAdj D x y) : (x∈C ↔ y∉C) := by
      have h := eq (.inr (x,y))
      simp only [fam,hxy,if_true,LinearMap.add_apply,proj,LinearMap.proj_apply] at h
      rw [pair_indicator (opposite hA hB hxy.1 hxy.2.1 hxy.2.2)] at h
      exact indicator_pair h
    have prop {x y : Band} (r : Relation.ReflTransGen (localAdj D) x y) :
        (x∈C ↔ x∈A) ↔ (y∈C ↔ y∈A) := by
      induction r with
      | refl => rfl
      | tail _ h ih =>
        apply ih.trans
        have c := flip _ _ h
        have a := opposite hA hB h.1 h.2.1 h.2.2
        tauto
    obtain ⟨v,hv⟩ := hn
    by_cases h : v∈C ↔ v∈A
    · left
      ext x
      by_cases hx : x∈D
      · exact (prop (hconn v hv x hx)).mp h
      · exact hout x hx
    · right
      ext x
      by_cases hx : x∈D
      · have ha : ¬(x∈C ↔ x∈A) := fun eq => h ((prop (hconn v hv x hx)).mpr eq)
        have hb := different_iff hx
        tauto
      · exact (hout x hx).trans (same_iff hx)
  refine ⟨hne,hA,hB,total,?_,?_⟩
  · simp [total,LinearMap.sum_apply,hsame]
  · intro C hC hca hcb
    have hstrict : ∃ w, fam w (indic C)<fam w (indic A) := by
      by_cases h : ∃ w, fam w (indic C)<fam w (indic A)
      · exact h
      exfalso
      apply (hclass C ?_).elim hca hcb
      intro w
      exact le_antisymm (hmax C hC w) (le_of_not_gt (fun hx => h ⟨w,hx⟩))
    obtain ⟨w,hw⟩ := hstrict
    simp only [total,LinearMap.sum_apply]
    exact Finset.sum_lt_sum (fun z _ => hmax C hC z) ⟨w,Finset.mem_univ _,hw⟩
#print axioms chain_is_exposed
end StanleyGraph
