import PascalJet

open Polynomial Finset ToeplitzResidues
open scoped Polynomial BigOperators
namespace ModularToeplitz
variable {F : Type*} [Field F]

noncomputable def localMoment (S : Finset ℕ) (v : ℕ → F) {P : ℕ} (e r b : ℕ)
    (i : Fin P) : F :=
  ∑ t ∈ S.filter (fun t => t%e=r ∧ t%P=i.val), ((t/P).choose b : F)*v t

lemma split_residueSum {p : ℕ} [Fact p.Prime] [CharP F p] (S : Finset ℕ)
    (v : ℕ → F) (e r a b : ℕ) (c : Fin (p^a)) :
    residueSum S id (fun t => (t.choose (b*p^a+c.val) : F)*v t) e r =
      ∑ i : Fin (p^a), (i.val.choose c.val : F)*localMoment S v e r b i := by
  classical
  let P := p^a
  have hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
  have hc : c.val<P := c.isLt
  have hdiv : (b*P+c.val)/P=b := by
    rw [Nat.mul_comm, Nat.mul_add_div hP, Nat.div_eq_of_lt hc, add_zero]
  have hmod : (b*P+c.val)%P=c.val := by
    rw [Nat.mul_comm,Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
  simp only [localMoment, Finset.mul_sum, Finset.sum_filter,residueSum,id_eq]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  let i : Fin P := ⟨t%P,Nat.mod_lt _ hP⟩
  rw [Finset.sum_eq_single i]
  · dsimp [i]
    rw [choose_cast_split (F:=F) (p:=p) t (b*p^a+c.val) a]
    change (if t%e=r then ((t/P).choose ((b*P+c.val)/P) : F) *
      ((t%P).choose ((b*P+c.val)%P) : F)*v t else 0) = _
    rw [hdiv,hmod]
    by_cases hr : t%e=r <;> simp [hr, P] <;> ring
  · intro j _ hj
    have hn : t%P ≠ j.val := fun h => hj (Fin.ext h.symm)
    simp [show t % p^a ≠ j.val from hn]
  · simp

lemma fin_jet_indices {P L : ℕ} (hP : 0<P) (g : ℕ → Prop) :
    (∀ j<L*P, g j) ↔ ∀ b : Fin L, ∀ c : Fin P, g (b.val*P+c.val) := by
  constructor
  · intro h b c
    apply h
    calc
      b.val*P+c.val < b.val*P+P := Nat.add_lt_add_left c.isLt _
      _ = (b.val+1)*P := by rw [Nat.add_mul,one_mul]
      _ ≤ L*P := Nat.mul_le_mul_right _ b.isLt
  · intro h j hj
    let b : Fin L := ⟨j/P, (Nat.div_lt_iff_lt_mul hP).mpr hj⟩
    let c : Fin P := ⟨j%P,Nat.mod_lt _ hP⟩
    have he : b.val*P+c.val=j := by simpa [b,c,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div j P
    simpa only [he] using h b c

noncomputable def jetTarget {P L : ℕ} (g : Fin L → F) (b : Fin L) (c : Fin P) : F :=
  if h : L*(P-1) ≤ b.val*P+c.val ∧ b.val*P+c.val < L*P then
    g ⟨b.val*P+c.val-L*(P-1), by
      have hh : L*P = L*(P-1)+L := by
        have hP := c.isLt
        have hp' : P-1+1=P := by omega
        conv_lhs => rw [← hp']
        rw [Nat.mul_add,Nat.mul_one]
      omega⟩
  else 0

theorem modular_moments_iff_local_systems {p : ℕ} [Fact p.Prime] [CharP F p]
    (S : Finset ℕ) (v : ℕ → F) (e a L : ℕ) (he : 0<e) :
    (∀ j < L*p^a, ∃ g : F, (∀ r<e,
      residueSum S id (fun t => (t.choose j : F)*v t) e r=g) ∧
      (j<L*(p^a-1) → g=0)) ↔
    ∃ g : Fin L → F, ∀ r<e, ∀ b : Fin L, ∀ i : Fin (p^a),
      localMoment S v e r b.val i =
        ∑ c : Fin (p^a), (c.val.choose i.val : F)*(-1 : F)^(c.val-i.val)*jetTarget g b c := by
  classical
  let P := p^a
  have hP : 0<P := pow_pos (Fact.out : p.Prime).pos _
  have hh : L*P = L*(P-1)+L := by
    have hp' : P-1+1=P := by omega
    conv_lhs => rw [← hp']
    rw [Nat.mul_add,Nat.mul_one]
  let M : ℕ → ℕ → F := fun j r => residueSum S id (fun t => (t.choose j : F)*v t) e r
  change (∀ j < L*P, ∃ g : F, (∀ r<e, M j r=g) ∧ (j<L*(P-1) → g=0)) ↔ _
  constructor
  · intro h
    let g : Fin L → F := fun i => M (L*(P-1)+i.val) 0
    refine ⟨g,?_⟩
    intro r hr b
    apply (pascal_eq_iff_inverse hP _ _).mp
    intro c
    rw [← split_residueSum]
    change M (b.val*P+c.val) r = jetTarget g b c
    have H : b.val*P+c.val < L*P := ((fin_jet_indices hP (fun j => j<L*P)).mp (by simp)) b c
    obtain ⟨z,hz,hz0⟩ := h _ H
    rw [hz r hr]
    by_cases hu : L*(P-1) ≤ b.val*P+c.val
    · rw [jetTarget,dif_pos ⟨hu,H⟩]
      dsimp [g]
      rw [Nat.add_sub_of_le] <;> first | omega | skip
      exact (hz 0 he).symm
    · rw [jetTarget,dif_neg (fun h => hu h.1)]
      exact hz0 (by omega)
  · intro ⟨g,hg⟩
    refine (fin_jet_indices hP (fun j => ∃ z : F, (∀ r<e, M j r=z) ∧ (j<L*(P-1) → z=0))).mpr ?_
    intro b c
    refine ⟨jetTarget g b c, ?_, ?_⟩
    · intro r hr
      dsimp [M, P] at *
      rw [split_residueSum]
      exact (pascal_eq_iff_inverse hP _ _).mpr (hg r hr b) c
    · intro hz
      rw [jetTarget,dif_neg (fun h => by omega)]

#print axioms modular_moments_iff_local_systems
end ModularToeplitz
