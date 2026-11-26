import SupportPatterns

open Polynomial Finset
open scoped Polynomial Matrix BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

def distinctCols (Q : Finset ℕ) (e B x : ℕ) : Finset ℕ :=
  Q.image (fun q => (x+e*q)%B)

noncomputable def pascalSpan (L : ℕ) (X : Finset ℕ) : Submodule F (Fin L → F) :=
  Submodule.span F (Set.range (fun x : X => fun b : Fin L => (x.val.choose b.val : F)))

lemma column_range_eq {p : ℕ} [Fact p.Prime] [CharP F p]
    (S : Finset ℕ) (e a h L : ℕ) (he : 0<e) (co : e.Coprime (p^a))
    (hL : L≤p^h) (r : Fin (e*p^a)) :
    let P := p^a
    let B := p^h
    let hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
    LinearMap.range (locLin (F:=F) S L (crtIndex he hP r)) =
      pascalSpan L (distinctCols (quotientPattern S (e*P) r) e B (r.val/P)) := by
  intro P B hP
  rw [locLin,Matrix.range_mulVecLin]
  congr 1
  ext f
  constructor
  · rintro ⟨t,rfl⟩
    have ht := t.property
    have ht : t.val ∈ singleFiber S (e*P) r := (pairFiber_eq he hP co S r) ▸ ht
    let q := t.val/(e*P)
    have hq : q ∈ quotientPattern S (e*P) r := Finset.mem_image_of_mem _ ht
    have ht' : e*P*q+r.val=t.val := by
      have hh := (mem_filter.mp ht).2
      change t.val%(e*P)=r.val at hh
      rw [← hh,Nat.div_add_mod]
    have hdiv : t.val/P = r.val/P+e*q := by
      rw [← ht',show e*P*q+r.val=P*(e*q)+r.val by ring, Nat.mul_add_div hP,add_comm]
    refine ⟨⟨(r.val/P+e*q)%B, Finset.mem_image_of_mem _ hq⟩,?_⟩
    funext b
    change ((((r.val/P+e*q)%B).choose b.val : F)) = ((t.val/P).choose b.val : F)
    rw [hdiv, choose_cast_period (F:=F) (p:=p) (r.val/P+e*q) b.val h (b.isLt.trans_le hL)]
  · rintro ⟨x,rfl⟩
    obtain ⟨q,hq,hx⟩ := Finset.mem_image.mp x.property
    let t := e*P*q+r.val
    have ht : t ∈ singleFiber S (e*P) r := by
      rw [← rebuild_fiber]
      exact Finset.mem_image_of_mem _ hq
    have hmem : t ∈ locFiber S (crtIndex he hP r) := by
      rw [pairFiber_eq he hP co]
      exact ht
    have hdiv : t/P = r.val/P+e*q := by
      dsimp [t]
      rw [show e*P*q+r.val=P*(e*q)+r.val by ring, Nat.mul_add_div hP,add_comm]
    refine ⟨⟨t,hmem⟩,?_⟩
    funext b
    change ((t/P).choose b.val : F) = (x.val.choose b.val : F)
    rw [hdiv,choose_cast_period (F:=F) (p:=p) (r.val/P+e*q) b.val h (b.isLt.trans_le hL), hx]

theorem distinctCols_card_le (Q : Finset ℕ) (e B x : ℕ) (hB : 0<B) :
    (distinctCols Q e B x).card ≤ B := by
  calc
    _ ≤ (Finset.range B).card := ?_
    _ = B := Finset.card_range B
  apply Finset.card_le_card
  intro y hy
  obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hy
  exact Finset.mem_range.mpr (Nat.mod_lt _ hB)

lemma parameter_period_any {p : ℕ} [Fact p.Prime] [CharP F p]
    (a h L : ℕ) (hL : L≤p^h) (i j : Fin (p^a))
    (he : i.val % p^h = j.val % p^h) :
    parameterLin (F:=F) (L:=L) i = parameterLin j := by
  by_cases hh : h≤a
  · let k := a-h
    have hk : a=h+k := by dsimp [k]; omega
    revert i j he
    rw [hk]
    intro i j he
    exact parameter_period h _ L hL i j he
  · have H := pow_le_pow_right' (show 1≤p from (Fact.out : p.Prime).pos) (by omega : a≤h)
    rw [Nat.mod_eq_of_lt (i.isLt.trans_le H),Nat.mod_eq_of_lt (j.isLt.trans_le H)] at he
    rw [Fin.ext he]

#print axioms column_range_eq
#print axioms distinctCols_card_le
#print axioms parameter_period_any
end ModularToeplitz
