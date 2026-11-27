import Bank
import Features
import Mathlib.Data.List.FinRange

namespace Catalytic
open scoped BigOperators

variable {F : Type*} [Field F]

abbrev Time (l : ℕ) := Fin (2*2^l)

def view {h l : ℕ} (mem : Fin h → Bank F l) (w : Fin (h*2^l)) : F :=
  let v : Fin h × Fin (2^l) := finProdFinEquiv.symm w
  bankPrefix (mem v.1) (v.2.val+1)

theorem view_injective {h l : ℕ} : Function.Injective (@view F _ h l) := by
  intro a b hViews
  funext q
  apply bank_ext_by_prefix
  intro k hk
  cases k with
  | zero => simp [bankPrefix_zero]
  | succ j =>
    let i : Fin (2^l) := ⟨j,by omega⟩
    have hh := congrFun hViews (finProdFinEquiv (q,i))
    simpa [view,i,Nat.succ_eq_add_one] using hh

def physicalShift {h l : ℕ} (b : PairSymbol h → Fin h → F)
    (z : F) (mem : Fin h → Bank F l) (s : Time l) (x : PairSymbol h) :
    Fin h → Bank F l :=
  Function.update mem x.1
    (bankShift (mem x.1) (s.val/2+s.val%2) (z*b x x.1))

theorem physical_shift_view {h l : ℕ} (b : PairSymbol h → Fin h → F)
    (hb : ∀ x q, q≠x.1 → b x q=0)
    (z : F) (mem : Fin h → Bank F l) (s : Time l) (x : PairSymbol h) (w : Fin (h*2^l)) :
    view (physicalShift b z mem s x) w = view mem w+z*uPair b s x w := by
  let v : Fin h × Fin (2^l) := finProdFinEquiv.symm w
  change bankPrefix (physicalShift b z mem s x v.1) (v.2.val+1) =
    bankPrefix (mem v.1) (v.2.val+1) + z*(b x v.1*stepSign v.2 s)
  by_cases hh : v.1=x.1
  · rw [show physicalShift b z mem s x v.1 =
      bankShift (mem x.1) (s.val/2+s.val%2) (z*b x x.1) by
        unfold physicalShift
        rw [hh]
        exact Function.update_self _ _ _]
    rw [bankShift_read _ _ _ _ v.2.isLt, hh]
    by_cases hi : v.2.val<s.val/2+s.val%2 <;> simp [stepSign,hi]
  · simp [physicalShift,Function.update_of_ne hh,hb x v.1 hh]

def physicalRead {h l : ℕ} (a : PairSymbol h → Fin h → F)
    (mem : Fin h → Bank F l) (s : Time l) (x : PairSymbol h) : F :=
  a x x.1 * bankPrefix (mem x.1) ((pairIndex s).val+1)

theorem physical_read_dot {h l : ℕ} (a : PairSymbol h → Fin h → F)
    (ha : ∀ x q, q≠x.1 → a x q=0)
    (mem : Fin h → Bank F l) (s : Time l) (x : PairSymbol h) :
    physicalRead a mem s x = ∑ r : Fin (h*2^l), lPair a s x r*view mem r := by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [lPair,view,Equiv.symm_apply_apply,ite_mul,zero_mul,Finset.sum_ite_eq',
    Finset.mem_univ,if_true]
  rw [Finset.sum_eq_single x.1]
  · rfl
  · intro q _ hn
    rw [ha x q hn,zero_mul]
  · simp

def physicalFold {h l : ℕ} (b : PairSymbol h → Fin h → F) (z : F)
    (x : Time l → PairSymbol h) (pos : Time l → Bool)
    (ts : List (Time l)) (mem : Fin h → Bank F l) : Fin h → Bank F l :=
  ts.foldl (fun a t => if pos t then physicalShift b z a t (x t) else a) mem

theorem fold_view {h l : ℕ} (b : PairSymbol h → Fin h → F)
    (hb : ∀ x q, q≠x.1 → b x q=0) (z : F)
    (x : Time l → PairSymbol h) (pos : Time l → Bool)
    (ts : List (Time l)) (mem : Fin h → Bank F l) (w : Fin (h*2^l)) :
    view (physicalFold b z x pos ts mem) w = view mem w +
      z*(ts.map (fun t => if pos t then uPair b t (x t) w else 0)).sum := by
  induction ts generalizing mem with
  | nil => simp [physicalFold]
  | cons t ts ih =>
    change view (physicalFold b z x pos ts (if pos t then physicalShift b z mem t (x t) else mem)) w = _
    rw [ih]
    simp only [List.map_cons,List.sum_cons]
    cases he : pos t with
    | false => simp [he]
    | true => simp [he,physical_shift_view b hb,mul_add,add_assoc]

theorem chronological_view {h l : ℕ} (b : PairSymbol h → Fin h → F)
    (hb : ∀ x q, q≠x.1 → b x q=0) (z : F)
    (x : Time l → PairSymbol h) (pos : Time l → Bool)
    (mem : Fin h → Bank F l) (w : Fin (h*2^l)) :
    view (physicalFold b z x pos (List.finRange _) mem) w =
      view mem w + z*(∑ t, if pos t then uPair b t (x t) w else 0) := by
  rw [fold_view b hb]
  rw [← List.sum_toFinset _ (List.nodup_finRange _), List.toFinset_finRange]

theorem physical_tape_restoration {h l : ℕ} (b : PairSymbol h → Fin h → F)
    (hb : ∀ x q, q≠x.1 → b x q=0) (x : Time l → PairSymbol h)
    (mem : Fin h → Bank F l) :
    physicalFold b (-1) x (fun _ => true) (List.finRange _)
      (physicalFold b 1 x (fun _ => true) (List.finRange _) mem) = mem := by
  apply view_injective
  funext w
  rw [chronological_view b hb,chronological_view b hb]
  simp

/-- Pass-one snapshots are immediately after that event; pass-two snapshots are
    immediately before the reversal of that event. All positions run in order. -/
def physicalOutput {h l : ℕ} (a b : PairSymbol h → Fin h → F)
    (x : Time l → PairSymbol h) (mem : Fin h → Bank F l) : F :=
  let ts := List.finRange (2*2^l)
  let full := physicalFold b 1 x (fun _ => true) ts mem
  (∑ i, physicalRead a (physicalFold b 1 x (fun t => decide (t ≤ i)) ts mem) i (x i)) -
  (∑ i, physicalRead a (physicalFold b (-1) x (fun t => decide (t < i)) ts full) i (x i))

theorem prefix_inclusive {h l : ℕ} (b : PairSymbol h → Fin h → F)
    (x : Time l → PairSymbol h) (i : Time l) (w : Fin (h*2^l)) :
    (∑ t, if t ≤ i then uPair b t (x t) w else 0) =
      prefixRegister (uPair b) x i w + uPair b i (x i) w := by
  have he (t : Time l) :
      (if t ≤ i then uPair b t (x t) w else 0) =
        (if t < i then uPair b t (x t) w else 0) +
          (if t = i then uPair b t (x t) w else 0) := by
    rcases lt_trichotomy t i with H|H|H
    · simp [H.le,H,ne_of_lt H]
    · subst t; simp
    · simp [not_le_of_gt H,not_lt_of_ge H.le,ne_of_gt H]
  simp_rw [he,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true]
  rfl

theorem physical_exact {h l : ℕ} (a b : PairSymbol h → Fin h → F)
    (ha : ∀ x q, q≠x.1 → a x q=0) (hb : ∀ x q, q≠x.1 → b x q=0)
    (x : Time l → PairSymbol h) (mem : Fin h → Bank F l) :
    physicalOutput a b x mem = immediateReplay a b (view mem) x := by
  unfold physicalOutput immediateReplay
  simp only [physical_read_dot a ha,chronological_view b hb, Bool.decide_coe, decide_eq_true_eq,
    if_true, prefix_inclusive b, prefixRegister, wholeRegister, one_mul, neg_mul, neg_add_eq_sub,
    sub_eq_add_neg, add_assoc]

theorem physical_oneHot_exact {h l : ℕ} (i : F) (hi : i^2 = -1) (h₂ : (2:F) ≠ 0)
    (x : Time l → PairSymbol h) (mem : Fin h → Bank F l) :
    (2*2^l : ℕ)+2*physicalOutput (splitA i oneHot) (splitB i oneHot) x mem =
      squareFrequency x := by
  rw [physical_exact _ _ (fun x q hq => (oneHot_sparse i x q hq).1)
    (fun x q hq => (oneHot_sparse i x q hq).2)]
  exact oneHot_pair_exact i hi h₂ _ _

#print axioms physical_tape_restoration
#print axioms physical_oneHot_exact
end Catalytic
