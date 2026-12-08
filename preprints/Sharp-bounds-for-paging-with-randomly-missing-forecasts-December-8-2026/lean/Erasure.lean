import Phase
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators
noncomputable section
namespace AutoMath.PassivePaging

def avgMask (p : ℝ) : ℕ → ℕ → (Finset ℕ → ℝ) → ℝ
  | 0,_,f => f ∅
  | m+1,d,f => p*avgMask p m (d+1) (fun S=>f (insert d S))+(1-p)*avgMask p m (d+1) f

lemma avgmask_mono (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m d : ℕ) (f g : Finset ℕ → ℝ)
    (hh : ∀ S : Finset ℕ, (∀ q∈S,d≤q) → f S≤g S) :
    avgMask p m d f≤avgMask p m d g := by
  induction m generalizing d f g with
  | zero =>
    exact hh ∅ (by simp)
  | succ m ih =>
    rw [avgMask,avgMask]
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hp
      apply ih
      intro S hs
      apply hh
      intro q hq
      rcases mem_insert.mp hq with rfl|hq
      · rfl
      · exact Nat.le_trans (by omega) (hs q hq)
    · apply mul_le_mul_of_nonneg_left _ (by linarith)
      exact ih _ _ _ (fun S hs => hh S (fun q hq => Nat.le_trans (by omega) (hs q hq)))

lemma avgmask_congr (p : ℝ) (hp : 0≤p) (hp1 : p≤1) (m d : ℕ) (f g : Finset ℕ → ℝ)
    (hh : ∀ S : Finset ℕ, (∀ q∈S,d≤q) → f S=g S) :
    avgMask p m d f=avgMask p m d g :=
  le_antisymm (avgmask_mono p hp hp1 m d f g (fun S hs=>(hh S hs).le))
    (avgmask_mono p hp hp1 m d g f (fun S hs=>(hh S hs).ge))

lemma avgmask_const (p : ℝ) (m d : ℕ) (a : ℝ) : avgMask p m d (fun _=>a)=a := by
  induction m generalizing d with
  | zero => rfl
  | succ m ih =>
    rw [avgMask,ih]
    ring

lemma avgmask_add (p : ℝ) (m d : ℕ) (f g : Finset ℕ → ℝ) :
    avgMask p m d (fun S=>f S+g S)=avgMask p m d f+avgMask p m d g := by
  induction m generalizing d f g with
  | zero => rfl
  | succ m ih =>
    simp only [avgMask]
    rw [ih (d+1) (fun S=>f (insert d S)) (fun S=>g (insert d S)),ih (d+1) f g]
    ring

lemma avgmask_mul (p : ℝ) (m d : ℕ) (f : Finset ℕ → ℝ) (a : ℝ) :
    avgMask p m d (fun S=>a*f S)=a*avgMask p m d f := by
  induction m generalizing d f with
  | zero => rfl
  | succ m ih =>
    simp only [avgMask]
    rw [ih (d+1) (fun S=>f (insert d S)),ih (d+1) f]
    ring

def scan (A : Finset ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | m+1,d,q => if q=0 then 0 else
       1+scan A m (d+1) (if d∈A then q-1 else q)

lemma scan_congr {A B : Finset ℕ} (m d q : ℕ)
    (h : ∀ i, d≤i → (i∈A ↔ i∈B)) : scan A m d q=scan B m d q := by
  induction m generalizing d q with
  | zero => rfl
  | succ m ih =>
    rw [scan,scan]
    by_cases he : q=0
    · simp [he]
    · rw [if_neg he,if_neg he]
      have hg : (if d∈A then q-1 else q)=(if d∈B then q-1 else q) := by
        simp only [h d le_rfl]
      rw [hg,ih _ _ (fun i hi => h i (by omega))]

lemma scan_ignore_small (A : Finset ℕ) (m d i q : ℕ) (hi : i<d) :
    scan (insert i A) m d q=scan A m d q := by
  apply scan_congr
  intro k hk
  have hh : k≠i := by omega
  simp [hh]

lemma scan_le (A : Finset ℕ) (m d q : ℕ) : scan A m d q≤m := by
  induction m generalizing d q with
  | zero => rfl
  | succ m ih =>
    rw [scan]
    have h1 := ih (d+1) (q-1)
    have h2 := ih (d+1) q
    split_ifs <;> omega

def band (A : Finset ℕ) (d n : ℕ) := A.filter (fun i=>d≤i ∧ i<d+n)

lemma band_succ (A : Finset ℕ) (d n : ℕ) :
    (band A d (1+n)).card = (band A (d+1) n).card+(if d∈A then 1 else 0) := by
  by_cases hd : d∈A
  · rw [if_pos hd]
    have h : band A d (1+n)=insert d (band A (d+1) n) := by
      ext i
      simp only [band,mem_filter,mem_insert]
      constructor
      · rintro ⟨hi,hii,hii'⟩
        by_cases he : i=d
        · exact Or.inl he
        · exact Or.inr ⟨hi,by omega,by omega⟩
      · rintro (rfl|⟨hi,hii,hii'⟩)
        · exact ⟨hd,by omega,by omega⟩
        · exact ⟨hi,by omega,by omega⟩
    rw [h,card_insert_of_not_mem]
    simp [band]
  · rw [if_neg hd,add_zero]
    congr 1
    ext i
    simp only [band,mem_filter]
    constructor
    · rintro ⟨hi,hii,hii'⟩
      have he : i≠d := fun hg=>hd (hg ▸ hi)
      exact ⟨hi,by omega,by omega⟩
    · rintro ⟨hi,hii,hii'⟩
      exact ⟨hi,by omega,by omega⟩

theorem scan_cert (A : Finset ℕ) (m d q : ℕ) :
    scan A m d q=m ∨ q≤(band A d (scan A m d q)).card := by
  induction m generalizing d q with
  | zero => exact Or.inl rfl
  | succ m ih =>
    by_cases hq : q=0
    · exact Or.inr (by omega)
    · rw [scan,if_neg hq]
      let q' := if d∈A then q-1 else q
      have hrec := ih (d+1) q'
      rcases hrec with h|h
      · left
        change 1+scan A m (d+1) q'=m+1
        rw [h]
        omega
      · right
        change q≤(band A d (1+scan A m (d+1) q')).card
        rw [band_succ]
        by_cases hd : d∈A
        · rw [if_pos hd]
          dsimp [q'] at h ⊢
          simp [hd] at h ⊢
          omega
        · rw [if_neg hd]
          dsimp [q'] at h ⊢
          simp [hd] at h ⊢
          omega

theorem mean_scan_le (p : ℝ) (hp : 0<p) (hp1 : p≤1) (m d q : ℕ) :
    avgMask p m d (fun S=>(scan S m d q:ℝ)) ≤ (q:ℝ)/p := by
  induction m generalizing d q with
  | zero => simp [avgMask,scan,div_nonneg,Nat.cast_nonneg,hp.le]
  | succ m ih =>
    by_cases hq : q=0
    · simp [hq,scan,avgmask_const]
    · rw [avgMask]
      have hcast1 : avgMask p m (d+1) (fun S => (scan (insert d S) (m+1) d q:ℝ)) =
         avgMask p m (d+1) (fun S => 1+(scan S m (d+1) (q-1):ℝ)) := by
        apply avgmask_congr p hp.le hp1
        intro S hs
        rw [scan,if_neg hq,if_pos (mem_insert_self _ _),scan_ignore_small _ _ _ _ _ (by omega)]
        simp
      have hcast2 : avgMask p m (d+1) (fun S => (scan S (m+1) d q:ℝ)) =
         avgMask p m (d+1) (fun S => 1+(scan S m (d+1) q:ℝ)) := by
        apply avgmask_congr p hp.le hp1
        intro S hs
        have hn : d∉S := fun hd => (by have hh := hs d hd; omega : False)
        rw [scan,if_neg hq,if_neg hn]
        simp
      rw [hcast1,hcast2,avgmask_add,avgmask_add,avgmask_const]
      have hem := ih (d+1) (q-1)
      have heq := ih (d+1) q
      have hA := mul_le_mul_of_nonneg_left (add_le_add_left hem 1) hp.le
      have hB := mul_le_mul_of_nonneg_left (add_le_add_left heq 1) (sub_nonneg.mpr hp1)
      apply (add_le_add hA hB).trans
      rw [Nat.cast_sub (show 1≤q by omega),Nat.cast_one]
      field_simp [hp.ne']
      ring_nf
      exact le_rfl

#print axioms mean_scan_le
#print axioms scan_cert
end AutoMath.PassivePaging
