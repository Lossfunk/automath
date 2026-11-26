import Compression

open Polynomial Finset
open scoped BigOperators Polynomial Matrix
namespace ToeplitzResidues

def quotientPattern (S : Finset ℕ) (D : ℕ) (r : Fin D) : Finset ℕ :=
  (fiber S D r).image (fun t => t/D)

lemma rebuild_fiber (S : Finset ℕ) (D : ℕ) (r : Fin D) :
    (quotientPattern S D r).image (fun q => D*q+r.val) = fiber S D r := by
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
    (quotientPattern S D r).card = (fiber S D r).card := by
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
    have h' : D*q+r.val∈fiber S D r := mem_filter.mpr ⟨h,hm⟩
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

variable {F : Type*} [Field F] [CharZero F]

noncomputable def patternProduct (D : ℕ) (Q : Finset ℕ) : F[X] :=
  polyProduct Q (fun q => (D*q:ℕ))

lemma resProduct_translate (S : Finset ℕ) (D : ℕ) (r : Fin D) :
    resProduct (F:=F) S D r = taylor (-(r.val:F)) (patternProduct D (quotientPattern S D r)) := by
  rw [resProduct,←rebuild_fiber,polyProduct,Finset.prod_image (rebuild_injective r).injOn]
  symm
  change (taylorAlgHom (-(r.val:F))) (∏ q ∈ quotientPattern S D r, (X-C (↑(D*q):F))) = _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro q _
  change taylor (-(r.val:F)) (X-C ((D*q:ℕ):F))=_
  rw [map_sub,taylor_X,taylor_C,Nat.cast_add,C_add,C_neg]
  ring

/-- A bucket that is too long to enumerate already forces full rank
whenever its constant fiber size a is smaller than L. -/
theorem full_rank_large_deficient_bucket (S : Finset ℕ) (D L a : ℕ) (ha : a<L)
    (rs : Fin (a+1) → Fin D) (inj : Function.Injective rs)
    (Q : Finset ℕ) (hcard : Q.card=a)
    (hpat : ∀ i, quotientPattern S D (rs i)=Q) :
    (residueMatrix (F:=F) S D L).rank=L := by
  let v (i : Fin (a+1)) : F := -((rs i).val:F)
  let p : F[X] := patternProduct D Q
  have hinj : Function.Injective v := by
    intro i j h
    apply inj
    apply Fin.ext
    exact Nat.cast_inj.mp (neg_inj.mp h)
  have hp : p.Monic := monic_prod_X_sub_C _ _
  have hdeg : p.natDegree=a := by
    unfold p patternProduct polyProduct
    rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one,hcard]
  refine rank_full_of_translated_residues S D L a ha rs v hinj p hp.ne_zero hdeg ?_ ?_
  · intro i
    rw [←quotientPattern_card,hpat,hcard]
  · intro i
    rw [resProduct_translate,hpat]

#print axioms pattern_same_in_bucket
#print axioms full_rank_large_deficient_bucket
end ToeplitzResidues

namespace ToeplitzResidues
open scoped BigOperators

/-- Count for the case with no saturating deficient bucket. -/
theorem short_bucket_row_bound {b L : ℕ} (hb : b≤4)
    (a w : Fin b → ℕ) (ha : ∀ i, a i<L) (hw : ∀ i, w i≤a i) :
    (∑ i, w i*(L-a i)) ≤ 4*L^2 := by
  calc
    _ ≤ ∑ _ : Fin b, L*L :=
      Finset.sum_le_sum (fun i _ => Nat.mul_le_mul ((hw i).trans (ha i).le) (Nat.sub_le _ _))
    _ = b*(L*L) := by simp
    _ ≤ 4*L^2 := by simpa [pow_two] using Nat.mul_le_mul_right (L*L) hb

#print axioms short_bucket_row_bound
end ToeplitzResidues
