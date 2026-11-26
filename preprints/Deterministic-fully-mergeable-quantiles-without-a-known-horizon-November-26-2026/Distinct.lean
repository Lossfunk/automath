import Program
import Mathlib.Data.List.Nodup

namespace CompatibleCompactor
open DyadicCompactor Finset
open scoped BigOperators

section Relabel
variable {A A' : Type*} [LinearOrder A] [LinearOrder A']

/-- A shape-preserving relabeling of leaves that leaves all below-cut bits fixed. -/
inductive CutRel (q : A) (q' : A') : Tree A → Tree A' → Prop
  | leaf {x y} : (x ≤ q ↔ y ≤ q') → CutRel q q' (.leaf x) (.leaf y)
  | merge {u v u' v'} : CutRel q q' u u' → CutRel q q' v v' →
      CutRel q q' (.merge u v) (.merge u' v')

theorem CutRel.input_spec {q : A} {q' : A'} {T : Tree A} {U : Tree A'}
    (r : CutRel q q' T U) : U.input.length = T.input.length ∧
      plainRank q' U.input = plainRank q T.input := by
  induction r with
  | leaf h => simp [Tree.input,plainRank,h]
  | merge _ _ ih ih' =>
    simp [Tree.input,List.length_append,plainRank_append,ih.1,ih.2,ih'.1,ih'.2]

/-- Counts, not order within a cut class, determine the sorted right parity. -/
theorem CutRel.replay {q : A} {q' : A'} {T : Tree A} {U : Tree A'} {B : ℕ → ℕ}
    {h : ℕ} {x : List A} (e : Runs B T h x) (r : CutRel q q' T U) :
    ∃ y : List A', Runs B U h y ∧ y.length = x.length ∧ plainRank q' y = plainRank q x := by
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
  | @compact T U h x y _ _ hf hn it iu =>
    cases r with
    | merge rp rq =>
      obtain ⟨u,hu,ul,ur⟩ := it rp
      obtain ⟨v,hv,vl,vr⟩ := iu rq
      have hf' : (u++v).length = 2*B h := by simpa [List.length_append,ul,vl] using hf
      have e := exact_compact q hf
      have e' := exact_compact q' hf'
      exact ⟨_,.compact hu hv hf' hn,e'.1.trans e.1.symm,by
        rw [e'.2,e.2,plainRank_append,plainRank_append,ur,vr]⟩

end Relabel

/-- The unique numerical tag for an input-position i. Low tags are ≤N and
the high ones are >N whenever i<N. -/
def tag (N i : ℕ) (b : Bool) : ℕ := if b then N+i+1 else i

def tagged (N i : ℕ) : Tree Bool → Tree ℕ
  | .leaf b => .leaf (tag N i b)
  | .merge t u => .merge (tagged N i t) (tagged N (i+t.input.length) u)

def decode (N k : ℕ) : ℕ := if k ≤ N then k else k-(N+1)

theorem tag_decode {N i : ℕ} (hi : i<N) (b : Bool) :
    decode N (tag N i b) = i := by
  cases b <;> simp [tag,decode] <;> omega

theorem tagged_spec (T : Tree Bool) (N i : ℕ) (hi : i+T.input.length ≤ N) :
    CutRel false N T (tagged N i T) ∧ (tagged N i T).input.Nodup ∧
      ∀ k ∈ (tagged N i T).input, i ≤ decode N k ∧ decode N k < i+T.input.length := by
  induction T generalizing i with
  | leaf b =>
    have ht : i<N := by simp [Tree.input] at hi; omega
    refine ⟨.leaf ?_,by simp [tagged,Tree.input],?_⟩
    · cases b
      · change (false ≤ false ↔ i ≤ N)
        exact ⟨fun _ => ht.le, fun _ => le_rfl⟩
      · change (true ≤ false ↔ N+i+1 ≤ N)
        constructor
        · intro e; exact ((by decide : ¬ true ≤ false) e).elim
        · intro e; omega
    · intro k hk
      simp only [tagged,Tree.input,List.mem_singleton] at hk
      subst k
      simp [tag_decode ht,Tree.input]
  | merge t u it iu =>
    have ti : i+t.input.length ≤ N := by simp [Tree.input] at hi; omega
    have ui : i+t.input.length+u.input.length ≤ N := by
      simpa [Tree.input,Nat.add_assoc] using hi
    obtain ⟨rt,nt,ht⟩ := it i ti
    obtain ⟨ru,nu,hu⟩ := iu (i+t.input.length) ui
    refine ⟨.merge rt ru, ?_,?_⟩
    · apply List.nodup_append.mpr
      exact ⟨nt,nu,fun k kt ku => by have := (ht k kt).2; have := (hu k ku).1; omega⟩
    · intro k hk
      rcases List.mem_append.mp hk with h | h
      · obtain ⟨hl,hr⟩ := ht k h
        simp [Tree.input]
        omega
      · obtain ⟨hl,hr⟩ := hu k h
        simp [Tree.input]
        omega

/-- Exact finite-window adversary with pairwise distinct original keys on Nat. -/
theorem distinct_executable_window {B : ℕ → ℕ}
    (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    (a L : ℕ) (nonempty : 0 < L) (hw : (∑ i ∈ range L, 1/(B (a+i):ℝ)) ≤ 1) :
    ∃ (T : Tree ℕ) (q : ℕ), T.input.Nodup ∧ 0 < T.input.length ∧
      estimate q (eval B T) = 0 ∧
      2*(plainRank q T.input : ℝ) =
        (T.input.length : ℝ) * (∑ i ∈ range L, 1/(B (a+i):ℝ)) := by
  let top := a+L-1
  have he : top+1 = a+L := by dsimp [top]; omega
  have ha : a ≤ top := by dsimp [top]; omega
  have hBudget : 2*debt B (window a) (top+1) ≤ 1 := by rw [he,debt_double_range]; exact hw
  obtain ⟨T,k,run,hk,hzero,hmass,htrue⟩ :=
    finite_window pos dvd (q := false) (lo := false) (hi := true) (by decide) (by decide) ha hBudget
  let N := T.input.length
  let U := tagged N 0 T
  obtain ⟨rel,nd,_⟩ := tagged_spec T N 0 (by simp [N])
  obtain ⟨y,hy,_,hyz⟩ := rel.replay run
  obtain ⟨huLen,huRank⟩ := rel.input_spec
  have hlen : 0 < T.input.length := by rw [hmass]; exact Nat.mul_pos (by positivity) (pos top)
  refine ⟨U,N,nd,huLen ▸ hlen,?_,?_⟩
  · rw [show eval B U = atLevel (top+1) y from eval_of_runs pos hy,estimate_atLevel,hyz,hzero]
    simp
  · change 2*(plainRank N (tagged N 0 T).input : ℝ) =
      ((tagged N 0 T).input.length : ℝ) * _
    rw [huRank,huLen,htrue,← debt_double_range,← he]
    ring

#print axioms distinct_executable_window
end CompatibleCompactor

namespace CompatibleCompactor
open DyadicCompactor Finset
open scoped BigOperators
variable {A A' : Type*} [LinearOrder A] [LinearOrder A']

/-- A legal run assembled by quiet merges of already realized pure runs. -/
inductive QuietPack (B : ℕ → ℕ) : Tree A → List (Item A) → Prop
  | pure {T h x} : Runs B T h x → QuietPack B T (atLevel h x)
  | join {T U x y} : QuietPack B T x → QuietPack B U y →
      normal B (x++y) → QuietPack B (.merge T U) (x++y)

theorem QuietPack.eval_eq {B : ℕ → ℕ} (pos : ∀ h, 0 < B h) {T : Tree A} {x}
    (r : QuietPack B T x) : eval B T = x := by
  induction r with
  | pure h => exact eval_of_runs pos h
  | join _ _ hn ia ib =>
    rw [eval,ia,ib]
    exact normFuel_idle hn _

omit [LinearOrder A] in
theorem atLevel_labels (h : ℕ) (x : List A) :
    (atLevel h x).map Prod.snd = List.replicate x.length h := by
  simp [atLevel,List.map_map,Function.comp_def,← Function.const_def,List.map_const]

theorem level_length_labels {C : Type*} (z : List (Item C)) (h : ℕ) :
    (levelItems z h).length = ((z.map Prod.snd).filter (fun k => decide (k=h))).length := by
  induction z with
  | nil => rfl
  | cons p t ih => by_cases he : p.2=h <;> simp [levelItems,he,ih] at *

omit [LinearOrder A] [LinearOrder A'] in
theorem level_length_congr {x : List (Item A)} {y : List (Item A')}
    (eq : x.map Prod.snd = y.map Prod.snd) (h : ℕ) :
    (levelItems x h).length = (levelItems y h).length := by
  rw [level_length_labels x,level_length_labels y,eq]

theorem QuietPack.replay {B : ℕ → ℕ} {q : A} {q' : A'} {T : Tree A} {U : Tree A'}
    {x : List (Item A)} (p : QuietPack B T x) (r : CutRel q q' T U) :
    ∃ y, QuietPack B U y ∧ y.map Prod.snd = x.map Prod.snd := by
  induction p generalizing U with
  | @pure T h keys run =>
    obtain ⟨y,hy,l,_⟩ := r.replay run
    exact ⟨atLevel h y,.pure hy,by simp only [atLevel_labels,l]⟩
  | @join T U x z _ _ hn i i' =>
    cases r with
    | merge r r' =>
      obtain ⟨y,hy,ey⟩ := i r
      obtain ⟨y',hy',ey'⟩ := i' r'
      have equal : (y++y').map Prod.snd = (x++z).map Prod.snd := by simp [ey,ey']
      refine ⟨y++y',.join hy hy' (fun h => ?_),equal⟩
      rw [level_length_congr equal]
      exact hn h

theorem quietPack_range {B : ℕ → ℕ}
    (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1))
    {q lo hi : A} (hlo : lo ≤ q) (hhi : q < hi)
    (H : ℕ) (Hp : 0 < H) :
    ∃ (T : Tree A) (Y : List (Item A)), QuietPack B T Y ∧
      normal B Y ∧ (∀ p ∈ Y, p.2 < H) ∧
      (Y.length : ℝ) = ∑ h ∈ range H, (B h : ℝ) ∧
      (T.input.length : ℝ) = ∑ h ∈ range H, 2^h*(B h : ℝ) := by
  induction H using Nat.strong_induction_on with
  | h H ih =>
    obtain ⟨h,rfl⟩ : ∃ h, H=h+1 := ⟨H-1,by omega⟩
    obtain ⟨U,x,ru,hx⟩ := single_level_reachable pos dvd hlo hhi h
    have ⟨small, mass⟩ := runs_mass B pos ru
    have hu := pure_normal pos small
    have ux : ∀ p ∈ atLevel h x, p.2 < h+1 := by
      intro p hp
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hp
      exact Nat.lt_succ_self h
    rw [hx] at mass
    by_cases hz : h=0
    · subst h
      exact ⟨U,atLevel 0 x,.pure ru,hu,ux,by simp [atLevel,hx],by simp [mass]⟩
    · obtain ⟨T,Y,yp,yn,yl,yc,ym⟩ := ih h (Nat.lt_succ_self h) (Nat.pos_of_ne_zero hz)
      have hn := normal_pack_step yn hu yl
      refine ⟨.merge T U,Y ++ atLevel h x,.join yp (.pure ru) hn,hn,?_,?_,?_⟩
      · intro p hp
        exact (List.mem_append.mp hp).elim
          (fun hl => Nat.lt_trans (yl p hl) (Nat.lt_succ_self h)) (ux p)
      · rw [List.length_append,Nat.cast_add,yc,sum_range_succ]
        simp [atLevel,hx]
      · simp only [Tree.input,List.length_append,Nat.cast_add,ym,mass,sum_range_succ,
          Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

/-- The packed-space witness can also have pairwise distinct original keys. -/
theorem distinct_packed_reachable {B : ℕ → ℕ}
    (pos : ∀ h, 0 < B h) (dvd : ∀ h, B h ∣ B (h+1)) (H : ℕ) (Hp : 0 < H) :
    ∃ T : Tree ℕ, T.input.Nodup ∧ normal B (eval B T) ∧
      ((eval B T).length : ℝ) = ∑ h ∈ range H, (B h : ℝ) ∧
      (T.input.length : ℝ) = ∑ h ∈ range H, 2^h*(B h : ℝ) := by
  obtain ⟨T,x,pack,norm,_,len,mass⟩ := quietPack_range pos dvd
    (q := false) (lo := false) (hi := true) (by decide) (by decide) H Hp
  let N := T.input.length
  obtain ⟨rel,nd,_⟩ := tagged_spec T N 0 (by simp [N])
  obtain ⟨y,yp,levels⟩ := pack.replay rel
  have ey := yp.eval_eq pos
  refine ⟨tagged N 0 T,nd,?_,?_,?_⟩
  · rw [ey]
    intro h
    rw [level_length_congr levels]
    exact norm h
  · rw [ey]
    have lh := congrArg List.length levels
    simp only [List.length_map] at lh
    rw [lh,len]
  · rw [rel.input_spec.1,mass]

#print axioms distinct_packed_reachable
end CompatibleCompactor
