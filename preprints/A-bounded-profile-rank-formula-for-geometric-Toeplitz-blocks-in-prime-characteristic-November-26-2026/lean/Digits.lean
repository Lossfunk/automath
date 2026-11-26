import ModularRank

open Polynomial Finset ToeplitzResidues
open scoped Polynomial BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

theorem choose_cast_period {p : ℕ} [Fact p.Prime] [CharP F p]
    (x b h : ℕ) (hb : b<p^h) :
    (x.choose b : F) = ((x % p^h).choose b : F) := by
  rw [choose_cast_split (F:=F) (p:=p) x b h, Nat.div_eq_of_lt hb,
    Nat.mod_eq_of_lt hb, Nat.choose_zero_right, Nat.cast_one, one_mul]

lemma geom_pow_coeff {p : ℕ} [Fact p.Prime] [CharP F p]
    (a i : ℕ) (hi : i<p^a) :
    (((p^a-1).choose i : F)*(-1 : F)^(p^a-1-i))=1 := by
  have hg := geometric_wild_factor (F:=F) (p:=p) 1 a
  simp only [one_mul,geom,range_one,sum_singleton,pow_zero,one_pow,one_mul] at hg
  have h := congrArg (fun Q : F[X] => Q.coeff i) hg
  dsimp only at h
  have h' : ((∑ k ∈ range (p^a), X^k) : F[X]).coeff i = 1 := by
    have h := coeff_geom (F:=F) (p^a) i
    simpa only [geom, if_pos hi] using h
  rw [h',show (X-1 : F[X]) = X+C (-1) by simp [sub_eq_add_neg],coeff_X_add_C_pow] at h
  exact (by simpa [mul_comm] using h.symm)

lemma neg_pow_p_pow {p : ℕ} [Fact p.Prime] [CharP F p] (h : ℕ) :
    (-1 : F)^(p^h) = -1 := neg_one_pow_expChar_pow F p h

/-- If the upper index is in the final p^h-block of a p^a Pascal array,
the inverse Pascal entry depends on the lower index only modulo p^h. -/
theorem top_block_inverse_period {p : ℕ} [Fact p.Prime] [CharP F p]
    (h k c i : ℕ) (hc : c<p^h) (hi : i<p^(h+k)) :
    let B := p^h
    let T := (p^k-1)*B+c
    ((T.choose i : F)*(-1 : F)^(T-i)) =
      (((c.choose (i%B) : F)*(-1 : F)^(c-i%B))) := by
  intro B T
  have hB : 0<B := pow_pos (Fact.out : p.Prime).pos _
  have hK : 0<p^k := pow_pos (Fact.out : p.Prime).pos _
  have hdiv : T/B=p^k-1 := by
    change ((p^k-1)*B+c)/B=_
    rw [Nat.mul_comm,Nat.mul_add_div hB,Nat.div_eq_of_lt hc,add_zero]
  have hmod : T%B=c := by
    change ((p^k-1)*B+c)%B=c
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hc]
  have hi' : i<p^k*B := by simpa [B,pow_add,mul_comm] using hi
  have hq : i/B<p^k := (Nat.div_lt_iff_lt_mul hB).mpr (by simpa [mul_comm] using hi')
  change (T.choose i : F)*(-1 : F)^(T-i) =
    (c.choose (i%B) : F)*(-1 : F)^(c-i%B)
  rw [choose_cast_split (F:=F) (p:=p) T i h]
  change ((T/B).choose (i/B) : F)*((T%B).choose (i%B) : F)*(-1 : F)^(T-i) = _
  rw [hdiv,hmod]
  by_cases hl : i%B≤c
  · have ha : ((p^k-1)-i/B)*B+i/B*B=(p^k-1)*B := by
      rw [← Nat.add_mul,Nat.sub_add_cancel (by omega)]
    have hz : c-i%B+i%B=c := Nat.sub_add_cancel hl
    have hsum0 : i%B+i/B*B=i := by simpa [mul_comm] using Nat.mod_add_div i B
    have hsum : ((p^k-1)-i/B)*B+(c-i%B)+i=T := by
      dsimp [T]
      omega
    have he : T-i=((p^k-1)-i/B)*B+(c-i%B) := by omega
    rw [he,pow_add,Nat.mul_comm ((p^k-1)-i/B),pow_mul]
    change ((p^k-1).choose (i/B) : F)*(c.choose (i%B) : F)*
      (((-1:F)^(p^h))^(p^k-1-i/B)*(-1:F)^(c-i%B))=_
    rw [neg_pow_p_pow (F:=F) (p:=p)]
    rw [show ((p^k-1).choose (i/B) : F)*(c.choose (i%B) : F)*
        ((-1 : F)^(p^k-1-i/B)*(-1 : F)^(c-i%B)) =
        (((p^k-1).choose (i/B) : F)*(-1 : F)^(p^k-1-i/B))*
        ((c.choose (i%B) : F)*(-1 : F)^(c-i%B)) by ring,
      geom_pow_coeff (p:=p) k (i/B) hq,one_mul]
  · simp [Nat.choose_eq_zero_of_lt (by omega : c < i % B)]

theorem parameter_period {p : ℕ} [Fact p.Prime] [CharP F p]
    (h k L : ℕ) (hL : L≤p^h) (i j : Fin (p^(h+k)))
    (he : i.val % p^h = j.val % p^h) :
    parameterLin (F:=F) (L:=L) i = parameterLin j := by
  let B := p^h
  let P := p^(h+k)
  have hB : 0<B := pow_pos (Fact.out : p.Prime).pos _
  have hK : 0<p^k := pow_pos (Fact.out : p.Prime).pos _
  have hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
  have hP' : P=p^k*B := by dsimp [P,B]; rw [pow_add,mul_comm]
  have hPB : P=(p^k-1)*B+B := by
    rw [← Nat.succ_mul,show (p^k-1).succ=p^k by omega,hP']
  have hLP : L*P = L*(P-1)+L := by
    have hh : P=P-1+1 := by omega
    conv_lhs => rw [hh]
    rw [Nat.mul_add,Nat.mul_one]
  apply LinearMap.ext
  intro g
  funext b
  change (∑ c : Fin P, (c.val.choose i.val : F)*(-1:F)^(c.val-i.val)*jetTarget g b c) =
    ∑ c : Fin P, (c.val.choose j.val : F)*(-1:F)^(c.val-j.val)*jetTarget g b c
  apply Finset.sum_congr rfl
  intro c _
  by_cases hs : L*(P-1) ≤ b.val*P+c.val ∧ b.val*P+c.val < L*P
  · have hb := b.isLt
    have hc := c.isLt
    have hB' : (b.val+1)*P=b.val*P+P := by rw [Nat.add_mul,one_mul]
    have hb' : (b.val+1)*P≤L*P := Nat.mul_le_mul_right _ hb
    have hp'' : (b.val+1)*P+L ≤ L*P+B := Nat.add_le_add hb' hL
    have hc' : (p^k-1)*B ≤ c.val := by omega
    let z := c.val-(p^k-1)*B
    have hz : z<B := by dsimp [z]; omega
    have hcz : c.val=(p^k-1)*B+z := by dsimp [z]; omega
    simp only [hcz]
    rw [top_block_inverse_period (F:=F) (p:=p) h k z i.val hz i.isLt,
      top_block_inverse_period (F:=F) (p:=p) h k z j.val hz j.isLt,he]
  · have hz : jetTarget g b c=0 := dif_neg hs
    simp [hz]

#print axioms choose_cast_period
#print axioms top_block_inverse_period
#print axioms parameter_period
end ModularToeplitz
