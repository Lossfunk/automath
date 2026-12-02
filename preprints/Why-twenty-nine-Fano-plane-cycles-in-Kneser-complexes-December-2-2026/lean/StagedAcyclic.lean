import Mathlib.Data.Finset.Basic
import Mathlib.Data.Nat.Basic

namespace KneserIntegral

variable {V I : Type*}

/-- If every upward move preserves a bit and one creates it, a closed
alternating walk must destroy it on a downward move. -/
theorem a_down_step_removes_bit (k : ℕ) (a b : ℕ→V) (bit : V→Bool)
    (cycle : a k=a 0)
    (up : ∀ j<k, bit (a j)=true → bit (b j)=true)
    (p : ℕ) (hp : p<k)
    (hfirst : bit (a p)=false) (hlast : bit (b p)=true) :
    ∃ j<k, bit (b j)=true ∧ bit (a (j+1))=false := by
  by_contra hf
  push_neg at hf
  have hd (j : ℕ) (hj : j<k) (h : bit (b j)=true) : bit (a (j+1))=true := by
    cases he : bit (a (j+1))
    · exact False.elim (hf j hj h he)
    · rfl
  have grow (u : ℕ) (hu : u≤k) (h : bit (a u)=true) :
      ∀ v, u≤v → v≤k → bit (a v)=true := by
    intro v
    induction v with
    | zero =>
      intro hu' _
      have he : u=0 := by omega
      simpa [he] using h
    | succ v ih =>
      intro hle htop
      by_cases he : u=v+1
      · simpa [he] using h
      · exact hd v (by omega) (up v (by omega) (ih (by omega) (by omega)))
  have ht := grow (p+1) (by omega) (hd p hp hlast) k (by omega) (by omega)
  rw [cycle] at ht
  have hc := grow 0 (by omega) ht p (by omega) (by omega)
  rw [hfirst] at hc
  contradiction

/-- For an alternating walk all of whose vertices participate in staged matching,
a downward move removing the earliest pivot contradicts the matching rule. The
last hypothesis says a downward edge at stage s is impossible if both endpoints
were still free at stage s; otherwise that very pair would have been matched. -/
theorem earliest_stage_no_cycle (k : ℕ) (a b : ℕ→V)
    (bit : V→I→Bool) (born : V→ℕ) (pivot : ℕ→I) (cycle : a k=a 0)
    (up : ∀ j<k, ∀ i, bit (a j) i=true → bit (b j) i=true)
    (p : ℕ) (hp : p<k) (least : ∀ j<k, born (a p) ≤ born (a j))
    (same : ∀ j<k, born (b j) = born (a j))
    (hfirst : bit (a p) (pivot (born (a p)))=false)
    (hlast : bit (b p) (pivot (born (a p)))=true)
    (notMatchedDown : ∀ j<k, ∀ s, s≤born (b j) → s≤born (a (j+1)) →
      bit (b j) (pivot s)=true → bit (a (j+1)) (pivot s)=false → False) : False := by
  obtain ⟨j,hj,hb,ha⟩ := a_down_step_removes_bit k a b (fun t => bit t (pivot (born (a p))))
    cycle (fun i hi => up i hi _) p hp hfirst hlast
  apply notMatchedDown j hj (born (a p)) _ _ hb ha
  · rw [same j hj]
    exact least j hj
  · by_cases h : j+1=k
    · rw [h,cycle]
      exact least 0 (by omega)
    · exact least (j+1) (by omega)

end KneserIntegral
#print axioms KneserIntegral.earliest_stage_no_cycle
