import Window
import Mathlib.Data.List.MinMax

namespace CompatibleCompactor
open DyadicCompactor
variable {A : Type*} [LinearOrder A]

def overflow (B : ℕ → ℕ) (v : List (Item A)) : Option ℕ :=
  ((v.map Prod.snd).filter (fun h => decide (2*B h ≤ (levelItems v h).length))).min?

def normal (B : ℕ → ℕ) (v : List (Item A)) : Prop :=
  ∀ h, (levelItems v h).length < 2*B h

omit [LinearOrder A] in
theorem overflow_none {B : ℕ → ℕ} {v : List (Item A)} (hn : normal B v) :
    overflow B v = none := by
  unfold overflow
  rw [List.min?_eq_none_iff,List.filter_eq_nil_iff]
  intro h _
  intro ht
  exact (not_le_of_gt (hn h)) (of_decide_eq_true ht)

omit [LinearOrder A] in
theorem filter_level_same (h : ℕ) (x : List A) :
    levelItems (atLevel h x) h = atLevel h x := by
  induction x with
  | nil => rfl
  | cons p t ih => simp [levelItems,atLevel] at ih ⊢

omit [LinearOrder A] in
theorem filter_level_diff {h k : ℕ} (ne : h ≠ k) (x : List A) :
    levelItems (atLevel h x) k = [] := by
  induction x with
  | nil => rfl
  | cons p t ih => simp [levelItems,atLevel,ne] at ih ⊢

omit [LinearOrder A] in
theorem pure_normal {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) {h : ℕ} {x : List A}
    (hs : x.length < 2*B h) : normal B (atLevel h x) := by
  intro k
  by_cases he : h = k
  · subst k
    rw [filter_level_same]
    simpa [atLevel] using hs
  · rw [filter_level_diff he]
    simp
    have := pos k
    omega

omit [LinearOrder A] in
theorem pure_overflow {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) {h : ℕ} {x : List A}
    (hf : x.length = 2*B h) : overflow B (atLevel h x) = some h := by
  have non : x ≠ [] := by
    intro hh
    have := pos h
    simp [hh] at hf
    omega
  unfold overflow
  have hh : (levelItems (atLevel h x) h).length = 2*B h := by
    rw [filter_level_same]
    simpa [atLevel] using hf
  have levels : (atLevel h x).map Prod.snd = List.replicate x.length h := by
    simp [atLevel,List.map_map,Function.comp_def,← Function.const_def,List.map_const]
  rw [levels]
  have fil : (List.replicate x.length h).filter
      (fun k => decide (2*B k ≤ (levelItems (atLevel h x) k).length)) = List.replicate x.length h := by
    rw [List.filter_replicate]
    simp [hh]
  rw [fil]
  have mc (a b : ℕ) : min a b = a ∨ min a b = b := by
    by_cases h : a ≤ b
    · exact .inl (min_eq_left h)
    · exact .inr (min_eq_right (le_of_not_ge h))
  apply (List.min?_eq_some_iff (fun _ => le_rfl) mc (fun _ _ _ => le_min_iff)).mpr
  refine ⟨List.mem_replicate.mpr ⟨by simp [non],rfl⟩,fun k hk => ?_⟩
  have he := (List.mem_replicate.mp hk).2
  omega

def compactAt (B : ℕ → ℕ) (h : ℕ) (v : List (Item A)) : List (Item A) :=
  let x := sorted ((levelItems v h).map Prod.fst)
  atLevel (h+1) (half (x.take (2*B h))) ++
    (atLevel h (x.drop (2*B h)) ++ v.filter (fun p => !(decide (p.2 = h))))

theorem pure_compactAt {B : ℕ → ℕ} {h : ℕ} {x : List A}
    (hf : x.length = 2*B h) :
    compactAt B h (atLevel h x) = atLevel (h+1) (half (sorted x)) := by
  unfold compactAt
  rw [filter_level_same]
  have vals : (atLevel h x).map Prod.fst = x := by simp [atLevel,List.map_map,Function.comp_def]
  rw [vals]
  have ls : (sorted x).length = 2*B h := (List.mergeSort_perm x _).length_eq.trans hf
  have rem : (atLevel h x).filter (fun p => !decide (p.2 = h)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro p hp
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    simp
  simp [← ls, rem, show atLevel h ([] : List A) = [] from rfl]

def normFuel (B : ℕ → ℕ) : ℕ → List (Item A) → List (Item A)
  | 0,v => v
  | n+1,v =>
    match overflow B v with
    | none => v
    | some h => normFuel B n (compactAt B h v)

def normalize (B : ℕ → ℕ) (v : List (Item A)) : List (Item A) := normFuel B v.length v

theorem normFuel_idle {B : ℕ → ℕ} {v : List (Item A)} (hn : normal B v) (n : ℕ) :
    normFuel B n v = v := by
  cases n <;> simp [normFuel,overflow_none hn]

def eval (B : ℕ → ℕ) : Tree A → List (Item A)
  | .leaf a => [(a,0)]
  | .merge t u => normalize B (eval B t ++ eval B u)

theorem eval_of_runs {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) {T : Tree A} {h x}
    (hr : Runs B T h x) : eval B T = atLevel h x := by
  induction hr with
  | leaf a => rfl
  | quiet _ _ hs it iu =>
    simp only [eval,it,iu,← List.map_append, atLevel]
    exact normFuel_idle (pure_normal pos hs) _
  | @compact T U h x y _ _ hf hn it iu =>
    rw [eval,it,iu,show atLevel h x ++ atLevel h y = atLevel h (x++y) by simp [atLevel]]
    have pn : 0 < 2*B h := by have := pos h; omega
    have hl : 0 < (atLevel h (x++y)).length := by simpa only [atLevel,List.length_map,hf] using pn
    unfold normalize
    generalize (atLevel h (x++y)).length = N at hl ⊢
    cases N with
    | zero => omega
    | succ n =>
      rw [normFuel,pure_overflow pos hf]
      change normFuel B n (compactAt B h (atLevel h (x++y))) = _
      rw [pure_compactAt hf]
      have hnon : x++y ≠ [] := by intro he; rw [he] at hf; simp at hf; omega
      obtain ⟨a,_⟩ := List.exists_mem_of_ne_nil _ hnon
      have hout := (exact_compact a hf).1
      exact normFuel_idle (pure_normal pos (hout ▸ hn)) _

#print axioms eval_of_runs
end CompatibleCompactor

namespace CompatibleCompactor
open DyadicCompactor Finset
open scoped BigOperators
variable {A : Type*} [LinearOrder A]

theorem debt_eq_zero_below {B : ℕ → ℕ} {a h : ℕ} (ha : h ≤ a) :
    debt B (window a) h = 0 := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hx : ¬ a ≤ h := by omega
    simp [debt,window,hx,ih (by omega)]

theorem debt_double_range (B : ℕ → ℕ) (a L : ℕ) :
    2*debt B (window a) (a+L) = ∑ i ∈ range L, 1/(B (a+i) : ℝ) := by
  induction L with
  | zero => simp [debt_eq_zero_below (B := B) le_rfl]
  | succ L ih =>
    rw [Nat.add_succ, debt_step_of_window (Nat.le_add_right a L),sum_range_succ,← ih]
    ring

/-- The lower bound is realized by an input to the executable merge evaluator. -/
theorem executable_window {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi)
    (a L : ℕ) (nonempty : 0 < L) (hw : (∑ i ∈ range L, 1/(B (a+i):ℝ)) ≤ 1) :
    ∃ T : Tree A, 0 < T.input.length ∧
      estimate q (eval B T) = 0 ∧
      2*(plainRank q T.input : ℝ) =
        (T.input.length : ℝ) * (∑ i ∈ range L, 1/(B (a+i):ℝ)) := by
  let top := a+L-1
  have he : top+1 = a+L := by dsimp [top]; omega
  have ha : a ≤ top := by dsimp [top]; omega
  have hBudget : 2*debt B (window a) (top+1) ≤ 1 := by rw [he,debt_double_range]; exact hw
  obtain ⟨T,k,run,hk,hzero,hmass,htrue⟩ := finite_window pos dvd hlo hhi ha hBudget
  have hlen : 0 < T.input.length := by rw [hmass]; exact Nat.mul_pos (by positivity) (pos top)
  refine ⟨T,hlen,?_,?_⟩
  · rw [eval_of_runs pos run,estimate_atLevel,hzero]
    simp
  · rw [htrue,← debt_double_range,← he]
    ring

#print axioms executable_window
end CompatibleCompactor

namespace CompatibleCompactor
open DyadicCompactor Finset
open scoped BigOperators
variable {A : Type*} [LinearOrder A]

theorem single_level_reachable {B : ℕ → ℕ}
    (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi) (h : ℕ) :
    ∃ (T : Tree A) (x : List A), Runs B T h x ∧ x.length = B h := by
  let f := fun j => -(2*debt B (window h) j)
  have hl j (_ : h ≤ j) : f j < 1 := by dsimp [f]; linarith [debt_nonneg B (window h) j]
  have hs j (hj : h ≤ j) : f (j+1)+1/(B j:ℝ) ≤ f j := by
    dsimp [f]
    rw [debt_step_of_window hj]
    have e : 1/(B j:ℝ) = 2*(1/(2*(B j:ℝ))) := by ring
    rw [e]
    linarith
  have base := realize pos dvd hlo hhi h f hl hs h 0 (Nat.zero_le _) (by
    intro j eq bad
    omega)
  obtain ⟨M,hm⟩ := outSize_dvd dvd h
  have hm' : M*outSize B h = B h := by rw [hm]; ac_rfl
  have pM : 0 < M := by
    by_contra! mul_zero'
    have z : M=0 := by omega
    have bp := pos h
    simp [z] at hm
    omega
  let ds := List.replicate M 0
  have ds_non : ds ≠ [] := by simp [ds,show M ≠ 0 from Nat.ne_of_gt pM]
  have ds_small : ds.length*outSize B h < 2*B h := by
    simp only [ds,List.length_replicate,hm']
    have := pos h
    omega
  obtain ⟨packed⟩ := pack_quiet (outSize_pos pos h) ds ds_non ds_small (fun r hr => by
    have he : r=0 := (List.mem_replicate.mp hr).2
    subst r
    exact base)
  refine ⟨packed.tree,packed.keys,packed.run,?_⟩
  simpa [ds,hm'] using packed.len_eq

omit [LinearOrder A] in
theorem levelItems_append (u v : List (Item A)) (k : ℕ) :
    levelItems (u++v) k = levelItems u k ++ levelItems v k := by simp [levelItems]

omit [LinearOrder A] in
theorem levelItems_no_label {u : List (Item A)} {k : ℕ} (ha : ∀ p ∈ u, p.2 ≠ k) :
    levelItems u k = [] := by
  unfold levelItems
  rw [List.filter_eq_nil_iff]
  intro p hp
  simp [ha p hp]

omit [LinearOrder A] in
theorem normal_pack_step {B : ℕ → ℕ} {u : List (Item A)} {x : List A} {h : ℕ}
    (hu : normal B u) (hv : normal B (atLevel h x))
    (labels : ∀ p ∈ u, p.2 < h) : normal B (u ++ atLevel h x) := by
  intro k
  rw [levelItems_append]
  by_cases hk : h=k
  · subst k
    rw [levelItems_no_label (fun p hp => Nat.ne_of_lt (labels p hp))]
    exact hv h
  · rw [filter_level_diff hk,List.append_nil]
    exact hu k

/-- One normalized pure-level witness per level can coexist without a
single additional compaction. This realizes the simultaneous capacities. -/
theorem packed_reachable {B : ℕ → ℕ}
    (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi)
    (H : ℕ) (Hp : 0 < H) :
    ∃ T : Tree A,
      normal B (eval B T) ∧
      (∀ p ∈ eval B T, p.2 < H) ∧
      ((eval B T).length : ℝ) = ∑ h ∈ range H, (B h : ℝ) ∧
      (T.input.length : ℝ) = ∑ h ∈ range H, 2^h*(B h : ℝ) := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    obtain ⟨h,rfl⟩ : ∃ h, H=h+1 := ⟨H-1,by omega⟩
    obtain ⟨U,x,ru,hx⟩ := single_level_reachable pos dvd hlo hhi h
    have eu := eval_of_runs pos ru
    have xsmall : x.length < 2*B h := (runs_mass B pos ru).1
    have hu := pure_normal pos xsmall
    have ux : ∀ p ∈ atLevel h x, p.2 < h+1 := by
      intro p hp
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      exact Nat.lt_succ_self h
    have hm := (runs_mass B pos ru).2
    rw [hx] at hm
    by_cases hz : h = 0
    · subst h
      refine ⟨U,?_,?_,?_,?_⟩
      · rwa [eu]
      · rwa [eu]
      · simp [eu,atLevel,hx]
      · simp [hm]
    · have hpos : 0<h := Nat.pos_of_ne_zero hz
      obtain ⟨T,htn,htLabel,hCount,hMass⟩ := ih h (Nat.lt_succ_self h) hpos
      have hn := normal_pack_step htn hu htLabel
      have e : eval B (.merge T U) = eval B T ++ atLevel h x := by
        rw [eval,eu]
        exact normFuel_idle hn _
      refine ⟨.merge T U,e ▸ hn,?_,?_,?_⟩
      · intro p hp
        rw [e] at hp
        exact (List.mem_append.mp hp).elim (fun hl => (Nat.lt_trans (htLabel p hl) (Nat.lt_succ_self h))) (ux p)
      · rw [e,List.length_append,Nat.cast_add,hCount,sum_range_succ]
        simp [atLevel,hx]
      · simp only [Tree.input,List.length_append,Nat.cast_add,hMass,hm,sum_range_succ,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

#print axioms single_level_reachable
#print axioms packed_reachable
end CompatibleCompactor
