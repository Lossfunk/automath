import Distinct
import CompactorBarrier
import Mathlib.Algebra.BigOperators.Fin
namespace CompatibleCompactor
open DyadicCompactor
variable {A : Type*} [LinearOrder A]

def halfLeft : List A → List A
  | a :: _ :: t => a :: halfLeft t
  | _ => []

theorem splitParity (q : A) (pairs : List (A × A)) :
    (halfLeft (flattenPairs pairs)).length = pairs.length ∧
    plainRank q (halfLeft (flattenPairs pairs)) + plainRank q (half (flattenPairs pairs)) =
      plainRank q (flattenPairs pairs) := by
  induction pairs with
  | nil => simp [halfLeft,half,flattenPairs,plainRank]
  | cons p t ih =>
    constructor
    · simp [flattenPairs,halfLeft,ih.1]
    · simp only [flattenPairs,halfLeft,half,plainRank] at *
      omega

theorem exact_compact_left (q : A) {n : ℕ} {x : List A} (hx : x.length = 2*n) :
    (halfLeft (sorted x)).length = n ∧
      plainRank q (halfLeft (sorted x)) = (plainRank q x + 1) / 2 := by
  have hp : (sorted x).Perm x := List.mergeSort_perm x _
  have hs : (sorted x).Pairwise (· ≤ ·) := List.sorted_mergeSort' (· ≤ ·) x
  obtain ⟨pairs, _, hf, hn⟩ := pairs_of_sorted _ hs (hp.length_eq.trans hx)
  have hr := (exact_compact q hx).2
  have hsplit := splitParity q pairs
  rw [hf,plainRank_perm q hp,hr] at hsplit
  exact ⟨hsplit.1.trans hn, by omega⟩

def keepParity (right : Bool) (x : List A) : List A :=
  if right then half (sorted x) else halfLeft (sorted x)

theorem keepParity_spec (q : A) (right : Bool) {n : ℕ} {x : List A} (hx : x.length = 2*n) :
    (keepParity right x).length = n ∧
      plainRank q (keepParity right x) = (plainRank q x + (if right then 0 else 1))/2 := by
  cases right
  · exact exact_compact_left q hx
  · simpa [keepParity] using exact_compact q hx

def cutCount (high : Bool) (q : A) (x : List A) : ℕ :=
  if high then x.length - plainRank q x else plainRank q x

theorem plainRank_le_length (q : A) (x : List A) : plainRank q x ≤ x.length := by
  induction x with
  | nil => simp [plainRank]
  | cons a t ih => simp only [plainRank,List.length_cons]; split <;> omega

theorem exact_compact_either (q : A) (high right : Bool)
    {n : ℕ} {x : List A} (hx : x.length = 2*n)
    (r d : ℕ) (hd : d ≤ (if high != right then 1 else 0)) (hcut : cutCount high q x = 2*r + d) :
    let ys := if right then half (sorted x) else halfLeft (sorted x)
    ys.length = n ∧ cutCount high q ys = r := by
  have hn := plainRank_le_length q x
  obtain ⟨h₁,h₂⟩ := exact_compact q hx
  obtain ⟨h₃,h₄⟩ := exact_compact_left q hx
  have divFloor : plainRank q x = 2*(plainRank q x / 2) + plainRank q x % 2 := by omega
  have divCeil : plainRank q x + 1 = 2*((plainRank q x + 1) / 2) + (plainRank q x + 1) % 2 := by omega
  cases high <;> cases right <;> simp [cutCount,h₁,h₂,h₃,h₄,hx] at hd hcut ⊢ <;> omega

end CompatibleCompactor
namespace CompatibleCompactor
open DyadicCompactor
open scoped BigOperators

/-- Weights charged to a parity choice, ignoring events outside the window. -/
def selectedWeight (high : Bool) (xs : List (Bool × ℕ)) : ℕ :=
  (xs.map (fun e => if high != e.1 then e.2 else 0)).sum

theorem selectedWeight_partition (xs : List (Bool × ℕ)) :
    selectedWeight false xs + selectedWeight true xs = (xs.map Prod.snd).sum := by
  induction xs with
  | nil => rfl
  | cons p t ih =>
    rcases p with ⟨side,w⟩
    cases side <;> simp [selectedWeight] at ih ⊢ <;> omega

theorem selectedWeight_majority (xs : List (Bool × ℕ)) :
    ∃ high, (xs.map Prod.snd).sum ≤ 2 * selectedWeight high xs := by
  have hp := selectedWeight_partition xs
  by_cases h : selectedWeight false xs ≤ selectedWeight true xs
  · exact ⟨true, by omega⟩
  · exact ⟨false, by omega⟩

/-- A maximum realizable count per pure child at each level. -/
theorem budgets_transfer {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    {h a M parent : ℕ}
    (hM : 0 < M) (hfull : M * outSize B h = 2 * B h)
    (hp : parent ≤ B h)
    (ht : a ≤ h → parent < B h)
    {d : ℕ} (hd : d ≤ if a ≤ h then 1 else 0) :
    let ds := demands M (2 * parent + d)
    ds.length = M ∧ ds.sum = 2 * parent + d ∧
      ∀ r ∈ ds, r ≤ outSize B h ∧
      ∀ j, h = j+1 → a ≤ j →
        (r : ℝ)/(B j : ℝ) ≤ (parent : ℝ)/(B h : ℝ) + 1/(B j : ℝ) := by
  intro ds
  have d₁ : d ≤ 1 := by split at hd <;> omega
  have hb : 2 * parent + d ≤ 2 * B h := by
    split at hd
    · rename_i ha
      have := ht ha
      omega
    · omega
  refine ⟨demands_length hM, demands_sum hM, ?_⟩
  intro r hr
  refine ⟨demands_capacity hM (hfull ▸ hb) hr, ?_⟩
  intro j hj _
  have bound := demands_fraction hM (pos h) (outSize_pos pos h) hfull (show 2 * parent + d ≤ 2 * parent + 1 by omega) hr
  simpa [show outSize B h = B j by simp [hj,outSize]] using bound

#print axioms exact_compact_either
#print axioms selectedWeight_majority
#print axioms budgets_transfer
end CompatibleCompactor
namespace CompatibleCompactor
open DyadicCompactor
open scoped BigOperators
variable {A : Type*} [LinearOrder A]

def fanout (B : ℕ → ℕ) (h : ℕ) : ℕ := (2 * B h) / outSize B h

theorem fanout_exact {B : ℕ → ℕ} (dvd : ∀ h, B h ∣ B (h+1)) (h : ℕ) :
    fanout B h * outSize B h = 2 * B h :=
  Nat.div_mul_cancel (dvd_mul_of_dvd_right (outSize_dvd dvd h) 2)

theorem fanout_pos {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    (dvd : ∀ h, B h ∣ B (h+1)) (h : ℕ) : 0 < fanout B h := by
  have he := fanout_exact dvd h
  by_contra! hz
  have hez : fanout B h = 0 := by omega
  rw [hez,zero_mul] at he
  have := pos h
  omega

/-- One parity choice per compaction, with no dependence on the keys.
At height h+1 the child count is exactly the number needed for one full block. -/
def MetaPlan (B : ℕ → ℕ) : ℕ → Type
  | 0 => Unit
  | h+1 => Bool × (Fin (fanout B h) → MetaPlan B h)

def Payload (B : ℕ → ℕ) (A : Type*) : ℕ → Type _
  | 0 => A
  | h+1 => Fin (fanout B h) → Payload B A h

def MetaPlan.keys (B : ℕ → ℕ) {A : Type*} : (h : ℕ) → Payload B A h → List A
  | 0, x => [x]
  | h+1, c => (List.ofFn fun i => MetaPlan.keys B h (c i)).flatten

def MetaPlan.out (B : ℕ → ℕ) : (h : ℕ) → MetaPlan B h → Payload B A h → List A
  | 0, _, x => [x]
  | h+1, p, c =>
    let full := (List.ofFn fun i => MetaPlan.out B h (p.2 i) (c i)).flatten
    keepParity p.1 full

def MetaPlan.pick (a : ℕ) (high right : Bool) (h : ℕ) : ℕ :=
  if a ≤ h ∧ high != right then 1 else 0

def MetaPlan.loss (B : ℕ → ℕ) (a : ℕ) (high : Bool) :
    (h : ℕ) → MetaPlan B h → ℕ
  | 0, _ => 0
  | h+1, p => (∑ i, MetaPlan.loss B a high h (p.2 i)) + 2^h * MetaPlan.pick a high p.1 h

theorem cutCount_append (high : Bool) (q : A) (x y : List A) :
    cutCount high q (x++y) = cutCount high q x + cutCount high q y := by
  have hx := plainRank_le_length q x
  have hy := plainRank_le_length q y
  cases high <;> simp [cutCount,plainRank_append]
  omega

theorem cutCount_flatten (high : Bool) (q : A) (x : List (List A)) :
    cutCount high q x.flatten = (x.map (cutCount high q)).sum := by
  induction x with
  | nil => simp [cutCount,plainRank]
  | cons a t ih => simp [cutCount_append,ih]

theorem cutCount_ofFn {M : ℕ} (high : Bool) (q : A) (xs : Fin M → List A) :
    cutCount high q (List.ofFn xs).flatten = ∑ i, cutCount high q (xs i) := by
  rw [cutCount_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

omit [LinearOrder A] in
theorem len_ofFn {M : ℕ} (xs : Fin M → List A) :
    (List.ofFn xs).flatten.length = ∑ i, (xs i).length := by
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  rfl

omit [LinearOrder A] in
theorem MetaPlan.input_mass {B : ℕ → ℕ} (dvd : ∀ h, B h ∣ B (h+1)) :
    ∀ h (x : Payload B A h), (MetaPlan.keys B h x).length = 2^h * outSize B h := by
  intro h
  induction h with
  | zero => intro x; simp [MetaPlan.keys,outSize]
  | succ h ih =>
    intro x
    simp only [MetaPlan.keys,len_ofFn,ih,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,outSize,pow_succ]
    calc
      _ = 2^h * (fanout B h * outSize B h) := by ac_rfl
      _ = 2^h * 2 * B h := by rw [fanout_exact dvd h]; ac_rfl

theorem demands_as_fun {M S : ℕ} (hp : 0 < M) :
    ∃ f : Fin M → ℕ, (List.ofFn f) = demands M S := by
  have g (l : List ℕ) (m : ℕ) (he : l.length = m) : ∃ f : Fin m → ℕ, List.ofFn f = l := by
    subst m
    exact ⟨l.get,List.ofFn_get l⟩
  exact g _ _ (demands_length hp)

theorem MetaPlan.realize {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi)
    (a : ℕ) (f : ℕ → ℝ) (high : Bool)
    (lt_one : ∀ j, a ≤ j → f j < 1)
    (recip_step : ∀ j, a ≤ j → f (j+1) + 1/(B j : ℝ) ≤ f j)
    (h : ℕ) (p : MetaPlan B h) (r : ℕ) (capR : r ≤ outSize B h)
    (fracR : ∀ j, h = j+1 → a ≤ j → (r : ℝ)/(B j : ℝ) ≤ f j) :
    ∃ x : Payload B A h,
      (MetaPlan.out B h p x).length = outSize B h ∧
      cutCount high q (MetaPlan.out B h p x) = r ∧
      cutCount high q (MetaPlan.keys B h x) = 2^h * r + MetaPlan.loss B a high h p := by
  induction h generalizing r with
  | zero =>
    have hr : r = 0 ∨ r = 1 := by simp [outSize] at capR; omega
    rcases hr with rfl | rfl
    · cases high
      · exact ⟨hi, by simp [MetaPlan.out,MetaPlan.keys,MetaPlan.loss,cutCount,outSize,plainRank,not_le_of_gt hhi]⟩
      · exact ⟨lo, by simp [MetaPlan.out,MetaPlan.keys,MetaPlan.loss,cutCount,outSize,plainRank,hlo]⟩
    · cases high
      · exact ⟨lo, by simp [MetaPlan.out,MetaPlan.keys,MetaPlan.loss,cutCount,outSize,plainRank,hlo]⟩
      · exact ⟨hi, by simp [MetaPlan.out,MetaPlan.keys,MetaPlan.loss,cutCount,outSize,plainRank,not_le_of_gt hhi]⟩
  | succ h ih =>
    change r ≤ B h at capR
    let M := fanout B h
    let d := MetaPlan.pick a high p.1 h
    have d_win : d ≤ if a ≤ h then 1 else 0 := by
      by_cases A : a ≤ h <;> by_cases Hend : high != p.1 <;> simp [d,MetaPlan.pick,A,Hend]
    have d_side : d ≤ if high != p.1 then 1 else 0 := by
      by_cases A : a ≤ h <;> by_cases Hend : high != p.1 <;> simp [d,MetaPlan.pick,A,Hend]
    have hc : a ≤ h → r < B h := by
      intro ha
      have t := (fracR h rfl ha).trans_lt (lt_one h ha)
      have hp : (0:ℝ) < B h := by exact_mod_cast pos h
      have t' := (div_lt_iff₀ hp).1 t
      exact_mod_cast (show (r:ℝ) < B h by simpa using t')
    have hM : 0 < M := fanout_pos pos dvd h
    have hfull : M * outSize B h = 2*B h := fanout_exact dvd h
    obtain ⟨z,hz⟩ := demands_as_fun (S := 2*r+d) hM
    have htd := budgets_transfer pos hM hfull capR hc d_win
    have hsum : ∑ i, z i = 2*r+d := by rw [← List.sum_ofFn,hz]; exact htd.2.1
    have children (i : Fin M) : ∃ x : Payload B A h,
        (MetaPlan.out B h (p.2 i) x).length = outSize B h ∧
        cutCount high q (MetaPlan.out B h (p.2 i) x) = z i ∧
        cutCount high q (MetaPlan.keys B h x) = 2^h * z i + MetaPlan.loss B a high h (p.2 i) := by
      have hm : z i ∈ demands M (2*r+d) := by rw [← hz]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
      obtain ⟨cap,rf⟩ := htd.2.2 (z i) hm
      apply ih (p.2 i) (z i) cap
      intro j eq ha
      have hj : a ≤ h := by omega
      have hparent := fracR h rfl hj
      have child := rf j eq ha
      rw [eq] at hparent child
      linarith [recip_step j ha]
    choose x hx using children
    let full := (List.ofFn fun i => MetaPlan.out B h (p.2 i) (x i)).flatten
    have len : full.length = 2*B h := by
      simp only [full,len_ofFn,fun i => (hx i).1,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact hfull
    have rank : cutCount high q full = 2*r + d := by
      simpa only [full,cutCount_ofFn,fun i => (hx i).2.1] using hsum
    have hcut := exact_compact_either q high p.1 len r d d_side rank
    refine ⟨x,hcut.1,hcut.2,?_⟩
    simp only [MetaPlan.keys,cutCount_ofFn,fun i => (hx i).2.2,MetaPlan.loss,Finset.sum_add_distrib,← Finset.mul_sum,pow_succ]
    change 2^h * (∑ i : Fin M, z i) + _ = _ + (_ + 2^h*d)
    rw [hsum]
    ring

#print axioms MetaPlan.realize
end CompatibleCompactor
namespace CompatibleCompactor
open DyadicCompactor
open scoped BigOperators
variable {A : Type*} [LinearOrder A]

theorem MetaPlan.total_loss {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    (dvd : ∀ h, B h ∣ B (h+1)) (a : ℕ) :
    ∀ h (p : MetaPlan B h),
    (MetaPlan.loss B a false h p : ℝ) + MetaPlan.loss B a true h p =
      (2:ℝ)^h * (outSize B h : ℝ) * debt B (window a) h := by
  intro h
  induction h with
  | zero => intro p; simp [MetaPlan.loss,debt]
  | succ h ih =>
    intro p
    have select_nat : MetaPlan.pick a false p.1 h + MetaPlan.pick a true p.1 h =
        if a ≤ h then 1 else 0 := by
      by_cases ha : a ≤ h <;> cases hp : p.1 <;> simp [MetaPlan.pick,ha,hp]
    have select : (MetaPlan.pick a false p.1 h : ℝ) + MetaPlan.pick a true p.1 h =
        if a ≤ h then 1 else 0 := by
      exact_mod_cast select_nat
    have he : (fanout B h : ℝ) * outSize B h = 2*B h := by exact_mod_cast fanout_exact dvd h
    have hp : (0:ℝ) < B h := by exact_mod_cast pos h
    simp only [MetaPlan.loss,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_sum]
    rw [add_add_add_comm,← Finset.sum_add_distrib,← mul_add,select]
    simp only [ih,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul]
    rw [show (fanout B h:ℝ) * (2^h * (outSize B h:ℝ) * debt B (window a) h) =
        2^h * ((fanout B h:ℝ) * outSize B h) * debt B (window a) h by ring,he]
    by_cases ha : a ≤ h
    · rw [if_pos ha,debt_step_of_window ha,pow_succ]
      simp only [outSize]
      field_simp [ne_of_gt hp]
      ring
    · simp only [if_neg ha,debt,window,decide_eq_true_eq,ha,if_false,add_zero,pow_succ,outSize,mul_zero]
      ring

theorem MetaPlan.executable_window {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    (dvd : ∀ h, B h ∣ B (h+1)) {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi)
    {a top : ℕ} (ha : a ≤ top) (budget : 2 * debt B (window a) (top+1) ≤ 1)
    (p : MetaPlan B (top+1)) :
    ∃ (x : Payload B A (top+1)) (high : Bool),
      (MetaPlan.out B (top+1) p x).length = B top ∧
      cutCount high q (MetaPlan.out B (top+1) p x) = 0 ∧
      (MetaPlan.keys B (top+1) x).length = 2^(top+1) * B top ∧
      ((MetaPlan.keys B (top+1) x).length : ℝ) * debt B (window a) (top+1) ≤
        2 * (cutCount high q (MetaPlan.keys B (top+1) x) : ℝ) := by
  let f := fun j => 2*debt B (window a) top - 2*debt B (window a) j
  have lt_top : 2*debt B (window a) top < 1 := by
    have bp : (0:ℝ)<B top := by exact_mod_cast pos top
    have hp : 0 < 1/(2*(B top:ℝ)) := by positivity
    rw [debt_step_of_window ha] at budget
    linarith
  have hf_lt (j : ℕ) (_ : a ≤ j) : f j < 1 := by
    dsimp [f]
    linarith [debt_nonneg B (window a) j]
  have hf_step (j : ℕ) (hj : a ≤ j) : f (j+1)+1/(B j:ℝ) ≤ f j := by
    dsimp [f]
    rw [debt_step_of_window hj]
    have e : 1/(B j:ℝ) = 2*(1/(2*(B j:ℝ))) := by ring
    rw [e]
    linarith
  have frac : ∀ j, top+1 = j+1 → a ≤ j → (0:ℝ)/(B j:ℝ) ≤ f j := by
    intro j hj _
    have he : j=top := by omega
    simp [f,he]
  have both (high : Bool) := MetaPlan.realize pos dvd hlo hhi a f high hf_lt hf_step (top+1) p 0 (Nat.zero_le _) (by simpa using frac)
  have e := MetaPlan.total_loss pos dvd a (top+1) p
  obtain ⟨high,hd⟩ : ∃ high, (MetaPlan.loss B a false (top+1) p : ℝ) + MetaPlan.loss B a true (top+1) p ≤
    2 * (MetaPlan.loss B a high (top+1) p : ℝ) := by
    by_cases h : MetaPlan.loss B a false (top+1) p ≤ MetaPlan.loss B a true (top+1) p
    · have hl : (MetaPlan.loss B a false (top+1) p : ℝ) ≤ MetaPlan.loss B a true (top+1) p := by exact_mod_cast h
      exact ⟨true, by linarith⟩
    · have hnat : MetaPlan.loss B a true (top+1) p ≤ MetaPlan.loss B a false (top+1) p := by omega
      have hl : (MetaPlan.loss B a true (top+1) p : ℝ) ≤ MetaPlan.loss B a false (top+1) p := by exact_mod_cast hnat
      exact ⟨false, by linarith⟩
  obtain ⟨x,len,res,rank⟩ := both high
  have hm := MetaPlan.input_mass dvd (top+1) x
  refine ⟨x,high,len,res,hm,?_⟩
  rw [rank,hm,Nat.mul_zero,zero_add]
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,← e]
  exact hd

#print axioms MetaPlan.total_loss
#print axioms MetaPlan.executable_window
end CompatibleCompactor
namespace CompatibleCompactor
open DyadicCompactor
open scoped BigOperators
variable {A : Type*} [LinearOrder A]

/-- A binary merge with a key-independent postorder tape of parity choices.
No action is taken at a quiet merge; a full merge chooses exactly its taped side. -/
inductive MetaRuns (B : ℕ → ℕ) : Tree A → ℕ → List A → List Bool → Prop
  | leaf (x : A) : MetaRuns B (.leaf x) 0 [x] []
  | quiet {T U h x y sx sy} : MetaRuns B T h x sx → MetaRuns B U h y sy →
      (x ++ y).length < 2*B h → MetaRuns B (.merge T U) h (x++y) (sx++sy)
  | compact {T U h x y sx sy} (right : Bool) : MetaRuns B T h x sx → MetaRuns B U h y sy →
      (x++y).length = 2*B h → B h < 2*B (h+1) →
      MetaRuns B (.merge T U) (h+1) (keepParity right (x++y)) (sx++sy++[right])

def MetaPlan.tape (B : ℕ → ℕ) : (h : ℕ) → MetaPlan B h → List Bool
  | 0, _ => []
  | h+1, p => (List.ofFn fun i => MetaPlan.tape B h (p.2 i)).flatten ++ [p.1]

theorem MetaPlan.out_len {B : ℕ → ℕ} (dvd : ∀ h, B h ∣ B (h+1)) (q : A) :
    ∀ (h : ℕ) (p : MetaPlan B h) (x : Payload B A h), (MetaPlan.out B h p x).length = outSize B h := by
  intro h
  induction h with
  | zero => intro p x; rfl
  | succ h ih =>
    intro p x
    apply (keepParity_spec q p.1 ?_).1
    simp only [len_ofFn, ih, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact fanout_exact dvd h

theorem fanout_many {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1)) (h : ℕ) :
    2 ≤ fanout B h := by
  obtain ⟨m,he⟩ := outSize_dvd dvd h
  have hm : 0 < m := by
    by_contra! z
    have hzero : m = 0 := by omega
    have := pos h
    rw [he,hzero,Nat.mul_zero] at this
    omega
  have hM : fanout B h = 2*m := by
    apply Nat.eq_of_mul_eq_mul_right (outSize_pos pos h)
    rw [fanout_exact dvd h,he]
    ac_rfl
  omega

theorem promotes_normal {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1)) (h : ℕ) :
    B h < 2*B (h+1) := by
  obtain ⟨m,hm⟩ := dvd h
  have hmp : 0 < m := by
    by_contra! z
    have hzero : m = 0 := by omega
    have := pos (h+1)
    rw [hm,hzero,Nat.mul_zero] at this
    omega
  have hle : B h ≤ B (h+1) := by rw [hm]; exact Nat.le_mul_of_pos_right _ hmp
  have := pos h
  omega

def Tree.shape : Tree A → Tree Unit
  | .leaf _ => .leaf ()
  | .merge t u => .merge t.shape u.shape

def forestShape : List (Tree Unit) → Tree Unit
  | [] => .leaf ()
  | [x] => x
  | x :: y :: t => .merge x (forestShape (y::t))

theorem forestShape_cons {a : Tree Unit} {as : List (Tree Unit)} (hn : as ≠ []) :
    forestShape (a::as) = .merge a (forestShape as) := by
  cases as <;> simp_all [forestShape]

def MetaPlan.layout (B : ℕ → ℕ) : ℕ → Tree Unit
  | 0 => .leaf ()
  | h+1 => forestShape (List.ofFn (fun (_ : Fin (fanout B h)) => MetaPlan.layout B h))

theorem CutRel.sameShape {A' : Type*} [LinearOrder A'] {q : A} {q' : A'} {T : Tree A} {U : Tree A'}
    (r : CutRel q q' T U) : T.shape = U.shape := by
  induction r with
  | leaf _ => rfl
  | merge _ _ h₁ h₂ => simp [Tree.shape,h₁,h₂]

structure Piece (B : ℕ → ℕ) (A : Type*) [LinearOrder A] (h : ℕ) where
  tree : Tree A
  out : List A
  tape : List Bool
  valid : MetaRuns B tree h out tape

theorem packMetaQuiet {B : ℕ → ℕ} {h : ℕ} (xs : List (Piece B A h))
    (nonempty : xs ≠ []) (small : (xs.map Piece.out).flatten.length < 2*B h) :
    ∃ T, MetaRuns B T h (xs.map Piece.out).flatten (xs.map Piece.tape).flatten ∧
      T.input = (xs.map (fun p => p.tree.input)).flatten ∧
      T.shape = forestShape (xs.map (fun p => p.tree.shape)) := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    by_cases hn : xs = []
    · subst xs
      exact ⟨p.tree,by simpa using p.valid,by simp,by simp [forestShape]⟩
    · have hs : (xs.map Piece.out).flatten.length < 2*B h := by
        simp only [List.map_cons,List.flatten_cons,List.length_append] at small
        omega
      obtain ⟨T,ht,hin,hsh⟩ := ih hn hs
      refine ⟨.merge p.tree T, .quiet p.valid ht small,by simp [Tree.input,hin],?_⟩
      simp only [Tree.shape,List.map_cons,hsh]
      symm
      exact forestShape_cons (by simpa using hn)

theorem packMetaFull {B : ℕ → ℕ} {h : ℕ} (right : Bool) (xs : List (Piece B A h))
    (many : 2 ≤ xs.length) (full : (xs.map Piece.out).flatten.length = 2*B h)
    (piece_pos : ∀ x ∈ xs, 0 < x.out.length) (hn : B h < 2*B (h+1)) :
    ∃ T, MetaRuns B T (h+1) (keepParity right (xs.map Piece.out).flatten)
        ((xs.map Piece.tape).flatten++[right]) ∧
      T.input = (xs.map (fun p => p.tree.input)).flatten ∧
      T.shape = forestShape (xs.map (fun p => p.tree.shape)) := by
  cases xs with
  | nil => simp at many
  | cons p xs =>
    have hne : xs ≠ [] := by intro he; simp [he] at many
    have hp : 0 < p.out.length := piece_pos p (by simp)
    have hs : (xs.map Piece.out).flatten.length < 2*B h := by
      simp only [List.map_cons,List.flatten_cons,List.length_append] at full
      omega
    obtain ⟨T,ht,hin,hsh⟩ := packMetaQuiet xs hne hs
    refine ⟨.merge p.tree T,?_,by simp [Tree.input,hin],?_⟩
    · simpa only [List.map_cons,List.flatten_cons] using MetaRuns.compact right p.valid ht full hn
    · simp only [Tree.shape,List.map_cons,hsh]
      symm
      exact forestShape_cons (by simpa using hne)

theorem MetaPlan.binary_replay {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    (dvd : ∀ h, B h ∣ B (h+1)) (q : A) :
    ∀ h (p : MetaPlan B h) (x : Payload B A h), ∃ T,
      MetaRuns B T h (MetaPlan.out B h p x) (MetaPlan.tape B h p) ∧
      T.input = MetaPlan.keys B h x ∧ T.shape = MetaPlan.layout B h := by
  intro h
  induction h with
  | zero =>
    intro _ x
    change A at x
    exact ⟨.leaf x,.leaf x,rfl,rfl⟩
  | succ h ih =>
    intro p x
    have kids (i : Fin (fanout B h)) := ih (p.2 i) (x i)
    choose trees hrun hinput hshape using kids
    let pcs : Fin (fanout B h) → Piece B A h := fun i =>
      ⟨trees i,MetaPlan.out B h (p.2 i) (x i),MetaPlan.tape B h (p.2 i),hrun i⟩
    let xs := List.ofFn pcs
    have many : 2 ≤ xs.length := by simpa [xs] using fanout_many pos dvd h
    have full : (xs.map Piece.out).flatten.length = 2*B h := by
      simp only [xs,List.map_ofFn,len_ofFn,Function.comp_apply,pcs,MetaPlan.out_len dvd q,
        Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      exact fanout_exact dvd h
    have pp : ∀ k ∈ xs, 0 < k.out.length := by
      intro k hk
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hk
      simpa [pcs,MetaPlan.out_len dvd q] using outSize_pos pos h
    obtain ⟨T,hT,hin,hsh⟩ := packMetaFull p.1 xs many full pp (promotes_normal pos dvd h)
    refine ⟨T,?_,?_,?_⟩
    · simpa [xs,pcs,List.map_ofFn,MetaPlan.out,MetaPlan.tape,Function.comp_def] using hT
    · simpa [xs,pcs,List.map_ofFn,MetaPlan.keys,Function.comp_def,hinput] using hin
    · simpa [xs,pcs,List.map_ofFn,MetaPlan.layout,Function.comp_def,hshape] using hsh

theorem CutRel.meta_replay {A' : Type*} [LinearOrder A'] {q : A} {q' : A'}
    {T : Tree A} {U : Tree A'} {B : ℕ → ℕ}
    {h : ℕ} {x : List A} {tape : List Bool} (e : MetaRuns B T h x tape) (r : CutRel q q' T U) :
    ∃ y : List A', MetaRuns B U h y tape ∧ y.length = x.length ∧ plainRank q' y = plainRank q x := by
  induction e generalizing U with
  | leaf a =>
    cases r with
    | @leaf _ b he => exact ⟨[b],.leaf b,rfl,by simp [plainRank,he]⟩
  | quiet _ _ hs it iu =>
    cases r with
    | merge rp rq =>
      obtain ⟨u,hu,ul,ur⟩ := it rp
      obtain ⟨v,hv,vl,vr⟩ := iu rq
      refine ⟨u++v,.quiet hu hv ?_,?_,?_⟩
      · simpa [List.length_append,ul,vl] using hs
      · simp [ul,vl]
      · simp [plainRank_append,ur,vr]
  | @compact T U h x y sx sy side _ _ hf hn it iu =>
    cases r with
    | merge rp rq =>
      obtain ⟨u,hu,ul,ur⟩ := it rp
      obtain ⟨v,hv,vl,vr⟩ := iu rq
      have hf' : (u++v).length = 2*B h := by simpa [List.length_append,ul,vl] using hf
      have e := keepParity_spec q side hf
      have e' := keepParity_spec q' side hf'
      exact ⟨_,.compact side hu hv hf' hn,e'.1.trans e.1.symm,by
        rw [e'.2,e.2,plainRank_append,plainRank_append,ur,vr]⟩

theorem MetaPlan.distinct_window {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    (dvd : ∀ h, B h ∣ B (h+1))
    {a top : ℕ} (ha : a ≤ top) (budget : 2 * debt B (window a) (top+1) ≤ 1)
    (p : MetaPlan B (top+1)) :
    ∃ (T : Tree ℕ) (q : ℕ) (keys : List ℕ) (high : Bool),
      T.input.Nodup ∧ T.shape = MetaPlan.layout B (top+1) ∧ MetaRuns B T (top+1) keys (MetaPlan.tape B (top+1) p) ∧
      keys.length = B top ∧ cutCount high q keys = 0 ∧
      T.input.length = 2^(top+1) * B top ∧
      (T.input.length : ℝ) * debt B (window a) (top+1) ≤
        2 * (cutCount high q T.input : ℝ) := by
  obtain ⟨payload,high,len,res,mass,err⟩ :=
    MetaPlan.executable_window pos dvd (q := false) le_rfl (by decide : false < true) ha budget p
  obtain ⟨T,run,input,shape⟩ := MetaPlan.binary_replay pos dvd false (top+1) p payload
  let N := T.input.length
  obtain ⟨rel,nodup,_⟩ := tagged_spec T N 0 (by simp [N])
  obtain ⟨keys,replay,klen,kr⟩ := rel.meta_replay run
  obtain ⟨ilen,ir⟩ := rel.input_spec
  refine ⟨tagged N 0 T,N,keys,high,nodup,rel.sameShape.symm.trans shape,replay,klen.trans len,?_,?_,?_⟩
  · simpa only [cutCount,klen,kr] using res
  · rw [ilen,input,mass]
  · simpa only [cutCount,ilen,ir,input] using err

#print axioms MetaPlan.binary_replay
#print axioms MetaPlan.distinct_window
end CompatibleCompactor
open Filter Finset
open scoped BigOperators Topology
namespace CompatibleCompactor
open DyadicCompactor

/-- Accuracy of a single fixed tape on the canonical binary layout at each height
forces bounded reciprocal windows, even with distinct input keys. -/
theorem metadata_accuracy_controls_windows
    (B : ℕ → ℕ) (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    (choosePlan : ∀ h, MetaPlan B h)
    {ε : ℝ} (hε : 0 ≤ ε)
    (accuracy : ∀ (h : ℕ) (T : Tree ℕ) (q : ℕ) (keys : List ℕ),
      T.input.Nodup → T.shape = MetaPlan.layout B h →
      MetaRuns B T h keys (MetaPlan.tape B h (choosePlan h)) →
      |(plainRank q T.input : ℝ) - (2:ℝ)^h * (plainRank q keys : ℝ)| ≤ ε*(T.input.length:ℝ)) :
    noBadWindow B (4*ε) := by
  intro a L hw
  by_cases hL : L=0
  · simp [hL]; positivity
  let top := a+L-1
  have he : top+1 = a+L := by dsimp [top]; omega
  have ha : a ≤ top := by dsimp [top]; omega
  have hdouble : 2*debt B (window a) (top+1) = ∑ i ∈ range L, 1/(B (a+i):ℝ) := by
    rw [he,debt_double_range]
  obtain ⟨T,q,keys,high,hnd,hshape,hreplay,hlen,hres,hmass,hlarge⟩ :=
    MetaPlan.distinct_window pos dvd ha (hdouble ▸ hw) (choosePlan (top+1))
  have hacc := accuracy (top+1) T q keys hnd hshape hreplay
  have hmassR : (T.input.length:ℝ) = (2:ℝ)^(top+1)*(keys.length:ℝ) := by
    rw [hlen,hmass]
    push_cast
    rfl
  have hcut : (cutCount high q T.input : ℝ) ≤ ε*(T.input.length:ℝ) := by
    cases high
    · have hz : plainRank q keys = 0 := by simpa [cutCount] using hres
      have hp : (0:ℝ) ≤ plainRank q T.input := by positivity
      simpa [cutCount,hz,abs_of_nonneg hp] using hacc
    · have hk : plainRank q keys = keys.length := by
        have hh := plainRank_le_length q keys
        simp only [cutCount,if_true,Nat.sub_eq_zero_iff_le] at hres
        omega
      have hinput := plainRank_le_length q T.input
      have hp : (plainRank q T.input : ℝ) ≤ T.input.length := by exact_mod_cast hinput
      rw [hk,← hmassR,abs_of_nonpos (sub_nonpos.mpr hp)] at hacc
      change (↑(T.input.length - plainRank q T.input) : ℝ) ≤ _
      rw [Nat.cast_sub hinput]
      linarith
  have hp : 0 < T.input.length := by rw [hmass]; exact Nat.mul_pos (by positivity) (pos top)
  apply (mul_le_mul_left (by exact_mod_cast hp : (0:ℝ)<T.input.length)).mp
  rw [← hdouble]
  linarith

theorem compatible_metadata_no_quadratic
    (B : ℕ → ℕ) (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    (choosePlan : ∀ h, MetaPlan B h)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1/4)
    (accuracy : ∀ (h : ℕ) (T : Tree ℕ) (q : ℕ) (keys : List ℕ),
      T.input.Nodup → T.shape = MetaPlan.layout B h →
      MetaRuns B T h keys (MetaPlan.tape B h (choosePlan h)) →
      |(plainRank q T.input : ℝ) - (2:ℝ)^h * (plainRank q keys : ℝ)| ≤ ε*(T.input.length:ℝ)) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ᶠ H in atTop,
      packedCount B H ≤ C*(1+Real.log (packedMass B H))^2 := by
  apply windows_exclude_eventual_log_square B pos (monotone_nat_of_le_succ fun n => Nat.le_of_dvd (pos _) (dvd n))
    (δ := 4*ε) (by positivity) (by linarith)
  exact metadata_accuracy_controls_windows B pos dvd choosePlan hε accuracy

#print axioms metadata_accuracy_controls_windows
#print axioms compatible_metadata_no_quadratic
end CompatibleCompactor
namespace CompatibleCompactor
open DyadicCompactor

/-- Legal action trace for an oracle on node addresses and overflow levels.
A fixed canonical tree and its metadata can be captured by an arbitrary
choice of oracle for that tree. Unlisted configurations are not needed. -/
inductive PolicyRuns (B : ℕ → ℕ) (oracle : List Bool → ℕ → Bool)
    {A : Type*} [LinearOrder A] : List Bool → Tree A → List (Item A) → Prop
  | leaf (path : List Bool) (x : A) : PolicyRuns B oracle path (.leaf x) (atLevel 0 [x])
  | quiet {path T U x y} : PolicyRuns B oracle (false::path) T x →
      PolicyRuns B oracle (true::path) U y →
      normal B (x++y) → PolicyRuns B oracle path (.merge T U) (x++y)
  | compact {path T U h x y} : PolicyRuns B oracle (false::path) T (atLevel h x) →
      PolicyRuns B oracle (true::path) U (atLevel h y) →
      (x++y).length = 2*B h → B h < 2*B (h+1) →
      PolicyRuns B oracle path (.merge T U) (atLevel (h+1) (keepParity (oracle path h) (x++y)))

variable {A : Type*} [LinearOrder A]

/-- All choices of sides realize the same level and the same count on
the tree of a pure always-right run. -/
theorem Runs.policy_replay {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    {T : Tree A} {h : ℕ} {out : List A} (r : Runs B T h out)
    (oracle : List Bool → ℕ → Bool) (path : List Bool) (q : A) :
    ∃ y, PolicyRuns B oracle path T (atLevel h y) ∧ y.length = out.length := by
  induction r generalizing path with
  | leaf x => exact ⟨[x],.leaf path x,rfl⟩
  | @quiet T U h x z _ _ hs it iu =>
    obtain ⟨u,hu,ul⟩ := it (false::path)
    obtain ⟨v,hv,vl⟩ := iu (true::path)
    have hs' : (u++v).length < 2*B h := by simpa [ul,vl] using hs
    have cap := pure_normal pos hs'
    rw [show atLevel h (u++v) = atLevel h u ++ atLevel h v by simp [atLevel]] at cap
    refine ⟨u++v,?_,by simp [ul,vl]⟩
    simpa [atLevel] using PolicyRuns.quiet hu hv cap
  | @compact T U h x z _ _ hf hn it iu =>
    obtain ⟨u,hu,ul⟩ := it (false::path)
    obtain ⟨v,hv,vl⟩ := iu (true::path)
    have hf' : (u++v).length = 2*B h := by simpa [ul,vl] using hf
    exact ⟨_,.compact hu hv hf' hn, (keepParity_spec q (oracle path h) hf').1.trans (exact_compact q hf).1.symm⟩

theorem QuietPack.policy_replay {B : ℕ → ℕ} (pos : ∀ h, 0 < B h)
    {T : Tree A} {x : List (Item A)} (p : QuietPack B T x)
    (oracle : List Bool → ℕ → Bool) (path : List Bool) (q : A) :
    ∃ y, PolicyRuns B oracle path T y ∧ y.map Prod.snd = x.map Prod.snd := by
  induction p generalizing path with
  | @pure T h keys run =>
    obtain ⟨y,hy,len⟩ := run.policy_replay pos oracle path q
    exact ⟨atLevel h y,hy,by simp only [atLevel_labels,len]⟩
  | @join T U x z _ _ hn i i' =>
    obtain ⟨y,hy,ey⟩ := i (false::path)
    obtain ⟨y',hy',ey'⟩ := i' (true::path)
    have eq : (y++y').map Prod.snd = (x++z).map Prod.snd := by simp [ey,ey']
    refine ⟨y++y',.quiet hy hy' (fun h => ?_),eq⟩
    rw [level_length_congr eq]
    exact hn h

theorem metadata_distinct_packed_reachable {B : ℕ → ℕ}
    (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    (H : ℕ) (Hp : 0 < H) :
    ∃ T : Tree ℕ, T.input.Nodup ∧ (T.input.length : ℝ) = packedMass B H ∧
      ∀ oracle, ∃ y, PolicyRuns B oracle [] T y ∧ normal B y ∧
      (y.length : ℝ) = packedCount B H := by
  obtain ⟨T,x,pack,norm,_,len,mass⟩ := quietPack_range pos dvd
    (q := false) (lo := false) (hi := true) (by decide) (by decide) H Hp
  let N := T.input.length
  obtain ⟨rel,nd,_⟩ := tagged_spec T N 0 (by simp [N])
  obtain ⟨y,yp,levels⟩ := pack.replay rel
  refine ⟨tagged N 0 T,nd,?_,?_⟩
  · rw [rel.input_spec.1,mass]; rfl
  · intro oracle
    obtain ⟨z,zp,zlevels⟩ := yp.policy_replay pos oracle [] N
    have e := zlevels.trans levels
    refine ⟨z,zp,?_,?_⟩
    · intro h; rw [level_length_congr e]; exact norm h
    · have lh := congrArg List.length e
      simp only [List.length_map] at lh
      rw [lh,len]; rfl

#print axioms metadata_distinct_packed_reachable
end CompatibleCompactor
open Filter Finset
open scoped BigOperators Topology
namespace CompatibleCompactor
open DyadicCompactor

theorem compatible_metadata_distinct_no_log_square
    (B : ℕ → ℕ) (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    (choosePlan : ∀ h, MetaPlan B h)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε < 1/4)
    (accuracy : ∀ (h : ℕ) (T : Tree ℕ) (q : ℕ) (keys : List ℕ),
      T.input.Nodup → T.shape = MetaPlan.layout B h →
      MetaRuns B T h keys (MetaPlan.tape B h (choosePlan h)) →
      |(plainRank q T.input : ℝ) - (2:ℝ)^h * (plainRank q keys : ℝ)| ≤ ε*(T.input.length:ℝ)) :
    ∀ C : ℝ, 0 < C → ∀ N₀ : ℕ, ∃ T : Tree ℕ,
      T.input.Nodup ∧ N₀ ≤ T.input.length ∧
      ∀ oracle, ∃ ys, PolicyRuns B oracle [] T ys ∧ normal B ys ∧
        C*(1+Real.log (T.input.length:ℝ))^2 < (ys.length:ℝ) := by
  intro C hC N₀
  have hno := compatible_metadata_no_quadratic B pos dvd choosePlan hε hε1 accuracy
  have hb : ¬ ∀ᶠ H in atTop, packedCount B H ≤ C*(1+Real.log (packedMass B H))^2 :=
    fun hh => hno ⟨C,hC,hh⟩
  have hf : ∃ H : ℕ, max N₀ 1 ≤ H ∧ C*(1+Real.log (packedMass B H))^2 < packedCount B H := by
    by_contra! hn
    apply hb
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with H hH
    exact hn H hH
  obtain ⟨H,hH,hgt⟩ := hf
  have hHp : 0 < H := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hH)
  obtain ⟨T,nd,mass,packed⟩ := metadata_distinct_packed_reachable pos dvd H hHp
  have Hmass : (H:ℝ) ≤ (T.input.length:ℝ) := by
    rw [mass]
    calc
      (H:ℝ) = ∑ _ ∈ range H, (1:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i _
        have hB : (1:ℝ)≤B i := by exact_mod_cast pos i
        have h2 : (1:ℝ)≤2^i := one_le_pow₀ (by norm_num)
        exact one_le_mul_of_one_le_of_one_le h2 hB
  have hgoal : N₀ ≤ T.input.length :=
    ((le_max_left _ _).trans hH).trans (by exact_mod_cast Hmass)
  refine ⟨T,nd,hgoal,?_⟩
  intro oracle
  obtain ⟨ys,run,norm,len⟩ := packed oracle
  exact ⟨ys,run,norm,by simpa [mass,len] using hgt⟩

#print axioms compatible_metadata_distinct_no_log_square
end CompatibleCompactor
