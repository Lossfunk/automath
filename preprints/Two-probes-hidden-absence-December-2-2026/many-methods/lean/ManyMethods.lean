import AtomicWidth
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.BigOperators.Fin

namespace HiddenAtom.Many
open scoped BigOperators
noncomputable section
variable {J I : Type*} [Fintype J]

def absent (x : I → ℝ) : ℝ := by
  classical
  exact if ∀ i, x i = 0 then 1 else 0

def domain (e : ℝ) (x : I → ℝ) :=
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ((∀ i, x i = 0) ∨ ∃ i, e ≤ x i)

def hit (x : I → ℝ) (i : I) (b : Bool) :=
  if b then x i else 1 - x i

def sameLaw (m n : J → ℝ) (x : J → I → ℝ) : Prop :=
  (∀ i b, expectation m (fun j => hit (x j) i b) =
    expectation n (fun j => hit (x j) i b)) ∧
  (∀ i k b c, expectation m (fun j => hit (x j) i b * hit (x j) k c) =
    expectation n (fun j => hit (x j) i b * hit (x j) k c))

def sameMoments (m n : J → ℝ) (x : J → I → ℝ) :=
  (∀ i, expectation m (fun j => x j i)=expectation n (fun j => x j i)) ∧
  (∀ i k, expectation m (fun j => x j i * x j k)=expectation n (fun j => x j i * x j k))

theorem law_iff (m n : J → ℝ) (x : J → I → ℝ) (hm : prob m) (hn : prob n) :
    sameLaw m n x ↔ sameMoments m n x := by
  constructor
  · rintro ⟨h,k⟩
    exact ⟨fun i => h i true,fun i k' => k i k' true true⟩
  · rintro ⟨h,k⟩
    have h₀ := hm.2.trans hn.2.symm
    constructor
    · intro i b
      have hh := h i
      unfold expectation at hh
      cases b <;> simp only [hit,expectation,if_true,if_false,Bool.false_eq_true,
        mul_sub,mul_one,Finset.sum_sub_distrib,h₀,hh]
    · intro i j b c
      have hi := h i
      have hj := h j
      have hk := k i j
      unfold expectation at hi hj hk
      cases b <;> cases c <;>
        simp only [hit,expectation,if_true,if_false,Bool.false_eq_true,mul_sub,sub_mul,
          mul_one,one_mul,Finset.sum_sub_distrib,hi,hj,hk,h₀]

variable [Fintype I]

def subtotal (x : I → ℝ) : ℝ := ∑ i, x i
def count : ℝ := Fintype.card I

theorem sum_bounds (e : ℝ) (x : I → ℝ) (h : domain e x) (hno : ¬∀ i, x i=0) :
    e ≤ subtotal x ∧ subtotal x ≤ count (I:=I) := by
  classical
  obtain ⟨i,hi⟩ := h.2.resolve_left hno
  refine ⟨hi.trans (Finset.single_le_sum (fun j _ => (h.1 j).1) (Finset.mem_univ i)),?_⟩
  apply (Finset.sum_le_sum (fun i _ => (h.1 i).2)).trans
  simp [count]

theorem poly_moments (m n : J → ℝ) (x : J → I → ℝ) (hm : prob m) (hn : prob n)
    (h : sameMoments m n x) (a b c : ℝ) :
    expectation m (fun j => a*(subtotal (x j))^2+b*subtotal (x j)+c) =
      expectation n (fun j => a*(subtotal (x j))^2+b*subtotal (x j)+c) := by
  classical
  have hv (w : J → ℝ) :
      expectation w (fun j => a*(subtotal (x j))^2+b*subtotal (x j)+c) =
      a*(∑ i, ∑ k, expectation w (fun j => x j i*x j k)) +
      b*(∑ i, expectation w (fun j => x j i)) + (∑ j, w j)*c := by
    unfold expectation subtotal
    simp only [pow_two,mul_add,Finset.sum_add_distrib,Finset.sum_mul_sum]
    have A :
        (∑ j, w j * (a * ∑ i, ∑ k, x j i * x j k)) =
          a * ∑ i, ∑ k, ∑ j, w j*(x j i*x j k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have B :
        (∑ j, w j * (b * ∑ i, x j i)) = b * ∑ i, ∑ j, w j*x j i := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [A,B,Finset.sum_mul]
  rw [hv m,hv n,hm.2,hn.2]
  simp only [h.1,h.2]

theorem all_method_upper (e : ℝ) (he : 0<e) (heK : e≤count (I:=I))
    (m n : J → ℝ) (x : J → I → ℝ) (hm : prob m) (hn : prob n)
    (xd : ∀ j, domain e (x j)) (same : sameLaw m n x) :
    |expectation m (fun j => absent (x j))-expectation n (fun j => absent (x j))| ≤
      ((count (I:=I)-e)/(count (I:=I)+e))^2 := by
  let K : ℝ := count (I:=I)
  let B : ℝ := (K-e)^2/4
  let D : ℝ := e*K+B
  have hk : 0<K := he.trans_le heK
  have hb : 0≤B := by dsimp [B]; positivity
  have hd : 0<D := add_pos_of_pos_of_nonneg (mul_pos he hk) hb
  let g : J→ℝ := fun j => ((subtotal (x j)-e)*(subtotal (x j)-K)+B/2)/D
  have hs : expectation m g=expectation n g := by
    convert poly_moments m n x hm hn ((law_iff m n x hm hn).mp same)
      (1/D) (-(e+K)/D) ((e*K+B/2)/D) using 2 <;> funext j <;>
      dsimp [g] <;> field_simp [hd.ne'] <;> ring
  have upper := upper_width m n (fun j => absent (x j)) g (ε:=B/(2*D)) hm hn (fun j => by
    classical
    rw [abs_le]
    by_cases hz : ∀ i, x j i=0
    · have hsum : subtotal (x j)=0 := by simp [subtotal,hz]
      simp only [absent,if_pos hz,g,hsum]
      have eq : 1-((0-e)*(0-K)+B/2)/D = B/(2*D) := by
        field_simp [hd.ne']
        dsimp [D]
        ring
      rw [eq]
      have hpos : 0≤B/(2*D) := div_nonneg hb (by positivity)
      constructor <;> linarith
    · have bounds := sum_bounds e (x j) (xd j) hz
      have low : -B≤(subtotal (x j)-e)*(subtotal (x j)-K) := by
        dsimp [B]
        nlinarith [sq_nonneg (subtotal (x j)-(e+K)/2)]
      have high := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr bounds.1)
        (sub_nonpos.mpr bounds.2)
      simp only [absent,if_neg hz,g,zero_sub]
      have eq : B/(2*D)=(B/2)/D := by ring
      have ng (a : ℝ) : -(a/D)=(-a)/D := by ring
      rw [eq,ng (B/2),ng ((subtotal (x j)-e)*(subtotal (x j)-K)+B/2)]
      constructor <;> (apply (div_le_div_iff_of_pos_right hd).mpr <;> linarith)) hs
  have eq : 2*(B/(2*D))=((K-e)/(K+e))^2 := by
    dsimp [D,B]
    have hk' : 0<K+e := add_pos hk he
    have hden : e*K+(K-e)^2/4 ≠ 0 := hd.ne'
    field_simp [hk'.ne',hden]
    <;> ring
  exact upper.trans_eq eq

def binaryRates : Fin 8 → Fin 3 → ℝ :=
  ![![0,0,0],![1,0,0],![0,1,0],![1,1,0],![0,0,1],![1,0,1],![0,1,1],![1,1,1]]
def evenPopulation : Fin 8 → ℝ :=
  ![1/4,0,0,1/4,0,1/4,1/4,0]
def oddPopulation : Fin 8 → ℝ :=
  ![0,1/4,1/4,0,1/4,0,0,1/4]

theorem evenProb : prob evenPopulation := by
  constructor
  · intro j; fin_cases j <;> norm_num [evenPopulation]
  · norm_num [evenPopulation,Fin.sum_univ_succ]

theorem oddProb : prob oddPopulation := by
  constructor
  · intro j; fin_cases j <;> norm_num [oddPopulation]
  · norm_num [oddPopulation,Fin.sum_univ_succ]

theorem binary_domain : ∀ j, domain 1 (binaryRates j) := by
  intro j
  fin_cases j <;> constructor
  all_goals first
    | intro i; fin_cases i <;> norm_num [binaryRates]
    | first
      | left; intro i; fin_cases i <;> (change (0:ℝ)=0; rfl)
      | right; first
        | exact ⟨0,by change (1:ℝ)≤1; exact le_rfl⟩
        | exact ⟨1,by change (1:ℝ)≤1; exact le_rfl⟩
        | exact ⟨2,by change (1:ℝ)≤1; exact le_rfl⟩

theorem binary_moments : sameMoments evenPopulation oddPopulation binaryRates := by
  constructor
  · intro i
    fin_cases i <;> norm_num [expectation,Fin.sum_univ_succ,evenPopulation,oddPopulation,binaryRates]
  · intro i k
    fin_cases i <;> fin_cases k <;>
      norm_num [expectation,Fin.sum_univ_succ,evenPopulation,oddPopulation,binaryRates]

theorem binary_absent_diff :
    expectation evenPopulation (fun j => absent (binaryRates j)) -
      expectation oddPopulation (fun j => absent (binaryRates j))=1/4 := by
  have az : absent (binaryRates 0)=1 := by
    apply if_pos
    intro i; fin_cases i <;> norm_num [binaryRates]
  have ap (j : Fin 8) (v : Fin 3) (hv : binaryRates j v=1) :
      absent (binaryRates j)=0 := if_neg (fun h => by simpa [hv] using h v)
  have b1 := ap 1 0 rfl
  have b2 := ap 2 1 rfl
  have b3 := ap 3 0 rfl
  have b4 := ap 4 2 rfl
  have b5 := ap 5 0 rfl
  have b6 := ap 6 1 rfl
  have b7 := ap 7 0 rfl
  norm_num [expectation,Fin.sum_univ_succ,evenPopulation,oddPopulation,az,b1,b2,b3,b4,b5,b6,b7]
  change 1/4+(1/4*absent (binaryRates 3)+
      (1/4*absent (binaryRates 5)+1/4*absent (binaryRates 6))) -
      (1/4*absent (binaryRates 4)+1/4*absent (binaryRates 7)) = 1/4
  rw [b3,b5,b6,b4,b7]
  norm_num

theorem three_certainty_exact :
    (∀ {L : Type*} [Fintype L] (m n : L→ℝ) (x : L→Fin 3→ℝ),
      prob m → prob n → (∀ j, domain 1 (x j)) → sameLaw m n x →
      |expectation m (fun j => absent (x j))-expectation n (fun j => absent (x j))|≤1/4) ∧
    (prob evenPopulation ∧ prob oddPopulation ∧ (∀ j, domain 1 (binaryRates j)) ∧
      sameLaw evenPopulation oddPopulation binaryRates ∧
      |expectation evenPopulation (fun j => absent (binaryRates j))-
        expectation oddPopulation (fun j => absent (binaryRates j))|=1/4) := by
  constructor
  · intro L _ m n x hm hn dom sim
    have h := all_method_upper 1 (by norm_num) (by norm_num [count]) m n x hm hn dom sim
    norm_num [count] at h
    exact h
  · exact ⟨evenProb,oddProb,binary_domain,
      (law_iff _ _ _ evenProb oddProb).mpr binary_moments,
      by rw [binary_absent_diff,abs_of_nonneg (by norm_num)]⟩

/-- The branch may stop or choose any next method after seeing the first bit. -/
inductive Policy (I : Type*) where
  | stop
  | probe (a : I) (next : Bool → Option I)

inductive Transcript where
  | none
  | one (b : Bool)
  | two (b c : Bool)

def terminalProbability (x : I → ℝ) : Policy I → Transcript → ℝ
  | .stop,.none => 1
  | .stop,_ => 0
  | .probe _ _,.none => 0
  | .probe a next,.one b =>
      match next b with
      | none => hit x a b
      | some _ => 0
  | .probe a next,.two b c =>
      match next b with
      | none => 0
      | some k => hit x a b * hit x k c

theorem all_policy_laws (m n : J → ℝ) (x : J → I → ℝ) (hm : prob m) (hn : prob n)
    (h : sameLaw m n x) (p : Policy I) (t : Transcript) :
    expectation m (fun j => terminalProbability (x j) p t) =
      expectation n (fun j => terminalProbability (x j) p t) := by
  cases p with
  | stop =>
    cases t <;> simp [terminalProbability,expectation,hm.2,hn.2]
  | probe a next =>
    cases t with
    | none => simp [terminalProbability,expectation]
    | one b =>
      cases hn' : next b with
      | none => simpa only [terminalProbability,hn'] using h.1 a b
      | some k => simp [terminalProbability,hn',expectation]
    | two b c =>
      cases hn' : next b with
      | none => simp [terminalProbability,hn',expectation]
      | some k => simpa only [terminalProbability,hn'] using h.2 a k b c

#print axioms all_policy_laws
#print axioms law_iff
#print axioms all_method_upper
#print axioms three_certainty_exact
end
end HiddenAtom.Many
