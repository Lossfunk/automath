import Weighted

open Finset
open scoped BigOperators
namespace Unshardable
variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq A] [DecidableEq V]

def allowed (w : V→ℕ) (R : ℕ) : Finset (Finset V) :=
  (Finset.univ.powerset).filter (fun S => ∑ v∈S,w v ≤ R)

def volume (q : ℕ) (w : V→ℕ) (R : ℕ) : ℕ :=
  ∑ S∈allowed w R,(q-1)^S.card

abbrev BallData (w : V→ℕ) (R : ℕ) (c : V→A) :=
  Σ S : allowed w R, (v : S.val) → {a : A // a≠c v.val}

def perturb (w : V→ℕ) (R : ℕ) (c : V→A) (z : BallData w R c) (v : V) : A :=
  if h : v∈z.1.val then (z.2 ⟨v,h⟩).val else c v

lemma diff_perturb (w : V→ℕ) (R : ℕ) (c : V→A) (z : BallData w R c) :
    diffSet (perturb w R c z) c=z.1.val := by
  ext v
  by_cases h : v∈z.1.val
  · simp [diffSet,perturb,h,(z.2 ⟨v,h⟩).property]
  · simp [diffSet,perturb,h]

lemma perturb_le (w : V→ℕ) (R : ℕ) (c : V→A) (z : BallData w R c) :
    wdist w (perturb w R c z) c ≤ R := by
  rw [wdist,diff_perturb]
  exact (Finset.mem_filter.mp z.1.property).2

lemma perturb_injective (w : V→ℕ) (R : ℕ) (c : V→A) :
    Function.Injective (perturb w R c) := by
  intro x y h
  obtain ⟨S,a⟩ := x
  obtain ⟨T,b⟩ := y
  have he : S=T := Subtype.ext (by
    rw [← diff_perturb w R c (⟨S,a⟩ : BallData w R c),
      ← diff_perturb w R c (⟨T,b⟩ : BallData w R c),h])
  subst T
  congr
  funext v
  apply Subtype.ext
  have hh := congrFun h v.val
  simpa only [perturb,dif_pos v.property] using hh

lemma card_exclude (a : A) : Fintype.card {b : A // b≠a} = Fintype.card A-1 := by
  rw [Fintype.card_subtype_compl]
  simp

theorem card_ballData (w : V→ℕ) (R : ℕ) (c : V→A) :
    Fintype.card (BallData w R c)=volume (Fintype.card A) w R := by
  classical
  rw [Fintype.card_sigma]
  simp only [Fintype.card_pi,card_exclude,Finset.prod_const,Finset.card_univ,Fintype.card_coe]
  exact Finset.sum_attach (allowed w R) (fun S => (Fintype.card A-1)^S.card)

variable {M : Type*} [Fintype M] [DecidableEq M]

/-- A recovery-incidence-weighted sphere-packing inequality. The code need
not be linear, and zero-incidence coordinates need not be discarded. -/
theorem weighted_packing (C : (M→A) → V→A) (D : M→Finset V)
    (hA : 1<Fintype.card A) (hD : ∀ i, Determines C (D i) i)
    (s R : ℕ) (hS : GapAt C s) (hR : 2*R<s) :
    volume (Fintype.card A) (degrees D) R ≤ (Fintype.card A)^(Fintype.card V-Fintype.card M) := by
  classical
  let q := Fintype.card A
  let k := Fintype.card M
  let n := Fintype.card V
  let w := degrees D
  let f : (Σ x : M→A, BallData w R (C x)) → V→A :=
    fun z => perturb w R (C z.1) z.2
  have hf : Function.Injective f := by
    intro x y he
    obtain ⟨a,u⟩ := x
    obtain ⟨b,v⟩ := y
    by_cases hab : a=b
    · subst b
      have hh : u=v := perturb_injective w R (C a) he
      subst v
      rfl
    · have hlo := gap_gives_weighted_distance C D hD s hS a b hab
      have h1 := perturb_le w R (C a) u
      have h2 := perturb_le w R (C b) v
      change perturb w R (C a) u = perturb w R (C b) v at he
      have ht := wdist_triangle w (C a) (perturb w R (C a) u) (C b)
      have g1 : wdist w (C a) (perturb w R (C a) u) ≤ R := by
        rw [wdist_comm w (C a)]; exact h1
      have g2 : wdist w (perturb w R (C a) u) (C b) ≤ R := by rw [he]; exact h2
      change s ≤ wdist w (C a) (C b) at hlo
      omega
  have hcard := Fintype.card_le_of_injective f hf
  rw [Fintype.card_sigma] at hcard
  change (∑ x : M→A, Fintype.card (BallData w R (C x))) ≤ _ at hcard
  simp only [card_ballData,Finset.sum_const,Finset.card_univ,
    Fintype.card_fun,smul_eq_mul] at hcard
  change q^k*volume q w R ≤ q^n at hcard
  have hdim : k≤n := by
    have h := Fintype.card_le_of_injective C (local_injective C D hD)
    simp only [Fintype.card_fun] at h
    by_cases hc : k≤n
    · exact hc
    · exact ((not_lt_of_ge h) (Nat.pow_lt_pow_right hA (Nat.lt_of_not_ge hc))).elim
  have hqp : 0<q^k := Nat.pow_pos (by dsimp [q]; omega)
  have hq : q^n=q^k*q^(n-k) := by rw [← pow_add,Nat.add_sub_of_le hdim]
  rw [hq] at hcard
  exact Nat.le_of_mul_le_mul_left hcard hqp

#print axioms card_ballData
#print axioms weighted_packing
end Unshardable
