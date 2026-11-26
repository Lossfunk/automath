import Digits

open Finset ToeplitzResidues
open scoped BigOperators
namespace ModularToeplitz

def singleFiber (S : Finset ℕ) (D : ℕ) (r : Fin D) := S.filter (fun t => t%D=r.val)

def quotientPattern (S : Finset ℕ) (D : ℕ) (r : Fin D) : Finset ℕ :=
  (singleFiber S D r).image (fun t => t/D)

lemma rebuild_fiber (S : Finset ℕ) (D : ℕ) (r : Fin D) :
    (quotientPattern S D r).image (fun q => D*q+r.val) = singleFiber S D r := by
  ext t
  constructor
  · intro ht
    obtain ⟨q,hq,e⟩ := Finset.mem_image.mp ht
    obtain ⟨u,hu,hq'⟩ := Finset.mem_image.mp hq
    have he := (mem_filter.mp hu).2
    change u % D = r.val at he
    rw [←hq',←he,Nat.div_add_mod] at e
    exact e ▸ hu
  · intro ht
    have he := (mem_filter.mp ht).2
    change t % D = r.val at he
    exact Finset.mem_image.mpr ⟨t/D,Finset.mem_image_of_mem _ ht,
       by rw [←he,Nat.div_add_mod]⟩

lemma rebuild_injective {D : ℕ} (r : Fin D) :
    Function.Injective (fun q => D*q+r.val) := by
  have hp : 0<D := Nat.zero_le _ |>.trans_lt r.isLt
  intro a b h
  exact Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h)

lemma quotientPattern_card (S : Finset ℕ) (D : ℕ) (r : Fin D) :
    (quotientPattern S D r).card = (singleFiber S D r).card := by
  rw [← rebuild_fiber,Finset.card_image_of_injective _ (rebuild_injective r)]

lemma mem_quotientPattern (S : Finset ℕ) (D : ℕ) (r : Fin D) (q : ℕ) :
    q∈quotientPattern S D r ↔ D*q+r.val∈S := by
  have hp : 0<D := Nat.zero_le _ |>.trans_lt r.isLt
  have hm : (D*q+r.val)%D=r.val := by
    rw [Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt r.isLt]
  constructor
  · intro h
    have hh := Finset.mem_image_of_mem (fun q => D*q+r.val) h
    rw [rebuild_fiber] at hh
    exact (mem_filter.mp hh).1
  · intro h
    have h' : D*q+r.val∈singleFiber S D r := mem_filter.mpr ⟨h,hm⟩
    rw [←rebuild_fiber] at h'
    obtain ⟨a,ha,he⟩ := Finset.mem_image.mp h'
    exact (rebuild_injective r he) ▸ ha

lemma below_bound_by_quotient (D B : ℕ) (r : Fin D) (q : ℕ) :
    D*q+r.val<B ↔ q < B/D ∨ q=B/D ∧ r.val<B%D := by
  have hD : 0<D := Nat.zero_le _ |>.trans_lt r.isLt
  have Bsplit := Nat.div_add_mod B D
  have hb : B%D<D := Nat.mod_lt _ hD
  rcases lt_trichotomy q (B/D) with lt | eq | gt
  · have hm := Nat.mul_le_mul_left D (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at hm
    constructor
    · intro _
      exact Or.inl lt
    · intro _
      omega
  · simp only [eq,lt_irrefl,false_or,true_and]
    omega
  · have hm := Nat.mul_le_mul_left D (Nat.succ_le_of_lt gt)
    rw [Nat.mul_succ] at hm
    have gne : q ≠ B/D := Nat.ne_of_gt gt
    simp only [Nat.not_lt_of_ge gt.le,gne,false_and,or_false]
    exact iff_false_intro (by omega)

/-- For the two support intervals, only comparisons against the three break
residues matter. This is the arithmetic step behind at most four buckets. -/
theorem pattern_same_in_bucket (D L R C c : ℕ) (r t : Fin D)
    (hs : (r.val<(c+C-R)%D) ↔ t.val<(c+C-R)%D)
    (he : (r.val<(c+C)%D) ↔ t.val<(c+C)%D)
    (hu : (r.val<(L*(D-1)+C)%D) ↔ t.val<(L*(D-1)+C)%D) :
    quotientPattern (positions D L R C c) D r =
      quotientPattern (positions D L R C c) D t := by
  ext q
  rw [mem_quotientPattern,mem_quotientPattern]
  simp only [positions,Finset.mem_filter,Finset.mem_range,← not_lt,below_bound_by_quotient,hs,he,hu]


def crtIndex {e P : ℕ} (he : 0<e) (hp : 0<P) (r : Fin (e*P)) : Fin e × Fin P :=
  (⟨r.val%e,Nat.mod_lt _ he⟩,⟨r.val%P,Nat.mod_lt _ hp⟩)

lemma pairFiber_eq {e P : ℕ} (he : 0<e) (hp : 0<P) (co : e.Coprime P)
    (S : Finset ℕ) (r : Fin (e*P)) :
    locFiber S (crtIndex he hp r) = singleFiber S (e*P) r := by
  ext t
  simp only [locFiber,singleFiber,mem_filter,crtIndex]
  have h := Nat.modEq_and_modEq_iff_modEq_mul (a:=t) (b:=r.val) co
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt r.isLt] at h
  rw [h]

lemma crtIndex_bijective {e P : ℕ} (he : 0<e) (hp : 0<P) (co : e.Coprime P) :
    Function.Bijective (crtIndex he hp) := by
  constructor
  · intro r s h
    have h₁ : r.val%e=s.val%e := congrArg (fun a : Fin e × Fin P => a.1.val) h
    have h₂ : r.val%P=s.val%P := congrArg (fun a : Fin e × Fin P => a.2.val) h
    have hb := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h₁,h₂⟩
    exact Fin.ext (hb.eq_of_lt_of_lt r.isLt s.isLt)
  · intro a
    let z := Nat.chineseRemainder co a.1.val a.2.val
    let r : Fin (e*P) := ⟨z.val,Nat.chineseRemainder_lt_mul co _ _ he.ne' hp.ne'⟩
    refine ⟨r,Prod.ext (Fin.ext ?_) (Fin.ext ?_)⟩
    · exact (show z.val % e = a.1.val % e from z.property.1).trans (Nat.mod_eq_of_lt a.1.isLt)
    · exact (show z.val % P = a.2.val % P from z.property.2).trans (Nat.mod_eq_of_lt a.2.isLt)

end ModularToeplitz
