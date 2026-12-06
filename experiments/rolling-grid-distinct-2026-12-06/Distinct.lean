import Lean

/-- The event is in bucket b when it lies in ((b-1)s,bs]. At grid report k,
it is included in the trailing w buckets exactly when k is in [b,b+w). -/
theorem grid_equiv (t b k s w : Int) (hs : 0 < s)
    (lo : (b-1)*s < t) (hi : t ≤ b*s) :
    ((k-w)*s < t ∧ t ≤ k*s) ↔ (b ≤ k ∧ k < b+w) := by
  have le_mul (a c : Int) (h : a ≤ c) : a*s ≤ c*s :=
    Int.mul_le_mul_of_nonneg_right h (by omega)
  constructor
  · intro ⟨h₁,h₂⟩
    constructor
    · by_cases hc : b ≤ k
      · exact hc
      · have h := le_mul k (b-1) (by omega)
        omega
    · by_cases hc : k < b+w
      · exact hc
      · have h := le_mul b (k-w) (by omega)
        omega
  · intro ⟨h₁,h₂⟩
    constructor
    · have h := le_mul (k-w) (b-1) (by omega)
      omega
    · have h := le_mul b k h₁
      omega

/-- Cut the occurrence's life at the next occurrence if it happens earlier.
An integer prefix sum of +1 on entry and -1 at that cutoff represents the
half-open interval, including coincident start and end. -/
theorem delta_interval (a b q : Int) (h : a ≤ b) :
    (if a ≤ q then (1:Int) else 0) - (if b ≤ q then 1 else 0)
    = (if a ≤ q ∧ q < b then 1 else 0) := by
  split <;> split <;> split <;> omega

/-- A latest observed bucket stands for all observations for this key:
if any earlier bucket hasn't expired then that latest bucket hasn't either. -/
theorem latest (seen : Int → Prop) (last q w : Int)
    (hl : seen last) (hlq : last ≤ q) (hmax : ∀ b, seen b → b ≤ q → b ≤ last) :
    (∃ b, seen b ∧ b ≤ q ∧ q < b+w) ↔ q < last+w := by
  constructor
  · intro ⟨b, hb, hbq, hbexp⟩
    have h := hmax b hb hbq
    omega
  · intro h
    exact ⟨last,hl,hlq,h⟩

theorem next_witness (seen : Int → Prop) (b next q : Int)
    (hnext : seen next) (horder : b < next)
    (hgap : ∀ c, seen c → b < c → next ≤ c) :
    (∀ c, seen c → c ≤ q → c ≤ b) ↔ q < next := by
  constructor
  · intro h
    by_cases hn : q < next
    · exact hn
    · have hc := h next hnext (by omega)
      omega
  · intro h c hc hcq
    by_cases hle : c ≤ b
    · exact hle
    · have hz := hgap c hc (by omega)
      omega

#print axioms grid_equiv
#print axioms delta_interval
#print axioms latest
#print axioms next_witness

/-- At a shared cut the previous contribution ends and the next starts.
The two interval indicators equal the one combined indicator. This justifies
dropping intermediate start/end events, including equal occurrence buckets. -/
theorem join_touching (a b c q : Int) (hab : a ≤ b) (hbc : b ≤ c) :
    (if a ≤ q ∧ q < b then (1:Int) else 0)
      + (if b ≤ q ∧ q < c then 1 else 0)
    = (if a ≤ q ∧ q < c then 1 else 0) := by
  split <;> split <;> split <;> omega
#print axioms join_touching

theorem route_code_injective (p₁ d₁ p₂ d₂ : Int)
    (hd₁ : 1 ≤ d₁ ∧ d₁ ≤ 265) (hd₂ : 1 ≤ d₂ ∧ d₂ ≤ 265)
    (h : p₁*266+d₁=p₂*266+d₂) :
    p₁=p₂ ∧ d₁=d₂ := by omega
#print axioms route_code_injective
