import Family

open scoped BigOperators
namespace BipartiteContracts.Model

variable {n : ℕ}

def cutState (x : Choice n) : Choice n := (fun i => !(x.1 i), x.2)

@[simp] theorem cutState_twice (x : Choice n) : cutState (cutState x) = x := by
  apply Prod.ext
  · funext i; simp [cutState]
  · rfl

def priceLoss (m : Model n) (p q : Fin n → ℚ) (x : Choice n) : ℚ :=
  ((∑ i,p i * bit (x.1 i)) + ∑ j,q j * bit (x.2 j)) - reward m x

/-- Terminal arcs with nonnegative capacities. Source side is encoded by true. -/
def terminalCap (w : ℚ) (s : Bool) : ℚ :=
    max w 0 * bit s + max (-w) 0 * bit (!s)

theorem not_bit (s : Bool) : bit (!s) = 1-bit s := by cases s <;> simp [bit]

theorem terminal_eq (w : ℚ) (s : Bool) :
    terminalCap w s = w*bit s - min w 0 := by
  rcases le_total 0 w with h|h
  · have hh : -w≤0 := by linarith
    simp [terminalCap,max_eq_left h,max_eq_right hh,min_eq_right h]
  · have hh : 0≤-w := by linarith
    simp [terminalCap,max_eq_right h,max_eq_left hh,min_eq_left h,not_bit]
    ring

theorem nor_bit (a b : Bool) :
    bit (a || b) + bit ((!a) && (!b)) = 1 := by cases a <;> cases b <;> simp [bit]

/-- Cut with sources s,t and two action layers. An edge i→j crosses the
cut iff left i is on the source side and right j is on the sink side. -/
def cutWeight (m : Model n) (p q : Fin n → ℚ) (s : Choice n) : ℚ :=
  ((∑ i,terminalCap (m.left i-p i) (s.1 i)) +
    ∑ j,terminalCap (q j-m.right j) (s.2 j)) +
    ∑ i,∑ j,m.edge i j * bit (s.1 i && !(s.2 j))

def shift (m : Model n) (p q : Fin n → ℚ) : ℚ :=
  ((∑ i, (m.left i-p i-min (m.left i-p i) 0)) +
    ∑ j, -min (q j-m.right j) 0) + ∑ i,∑ j,m.edge i j

/-- Exact all-price reduction, not just on the witnessing parameter ray. -/
theorem cut_price_identity (m : Model n) (p q : Fin n → ℚ) (x : Choice n) :
    cutWeight m p q (cutState x) = priceLoss m p q x + shift m p q := by
  have hl (i : Fin n) : terminalCap (m.left i-p i) (!(x.1 i)) =
      (p i-m.left i) * bit (x.1 i) +
      (m.left i-p i-min (m.left i-p i) 0) := by
    rw [terminal_eq,not_bit]; ring
  have hr (j : Fin n) : terminalCap (q j-m.right j) (x.2 j) =
      (q j-m.right j) * bit (x.2 j) + (-min (q j-m.right j) 0) := by
    rw [terminal_eq,sub_eq_add_neg]
  have he (i j : Fin n) : m.edge i j * bit ((!(x.1 i)) && (!(x.2 j))) =
      m.edge i j - m.edge i j * bit (x.1 i || x.2 j) := by
    have hc : bit ((!(x.1 i)) && (!(x.2 j))) = 1-bit (x.1 i || x.2 j) := by
      linarith [nor_bit (x.1 i) (x.2 j)]
    rw [hc]; ring
  simp only [cutWeight,cutState,hl,hr,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_mul,
    priceLoss,reward,shift]
  ring

theorem cut_min_iff (m : Model n) (p q : Fin n → ℚ) (x : Choice n) :
    (∀ y, priceLoss m p q x ≤ priceLoss m p q y) ↔
      ∀ s, cutWeight m p q (cutState x) ≤ cutWeight m p q s := by
  constructor
  · intro h s
    have hs : s=cutState (cutState s) := (cutState_twice s).symm
    have hh := add_le_add_right (h (cutState s)) (shift m p q)
    rw [← cut_price_identity,← cut_price_identity,cutState_twice] at hh
    exact hh
  · intro h y
    have hh := h (cutState y)
    rw [cut_price_identity,cut_price_identity] at hh
    linarith

theorem chosen_ray (m : Model n) (t : ℚ) (x : Choice n) :
    priceLoss m (fun i => t*m.costL i) (fun j => t*m.costR j) x = -utility m t x := by
  simp only [priceLoss,utility,expense,mul_add,mul_assoc,← Finset.mul_sum]
  ring

/-- The same examples have 2^n distinct unique min cuts on a one-parameter
network, with all nonterminal capacities constant. -/
theorem exponential_cuts (n : ℕ) (x : Fin n → Bool) :
    let m := family n
    let p := fun i => time x*m.costL i
    let q := fun j => time x*m.costR j
    ∀ s ≠ cutState (diagonal x),
      cutWeight m p q (cutState (diagonal x)) < cutWeight m p q s := by
  dsimp only
  intro s hs
  have hx : cutState s ≠ diagonal x := by
    intro h
    exact hs (by rw [← h,cutState_twice])
  have h := all_diagonal_strict x (cutState s) hx
  have hg := add_lt_add_right (neg_lt_neg h)
    (shift (family n) (fun i => time x*(family n).costL i)
      (fun j => time x*(family n).costR j))
  rw [← chosen_ray,← chosen_ray,← cut_price_identity,← cut_price_identity,cutState_twice] at hg
  exact hg

end BipartiteContracts.Model
#print axioms BipartiteContracts.Model.cut_price_identity
#print axioms BipartiteContracts.Model.cut_min_iff
#print axioms BipartiteContracts.Model.exponential_cuts
