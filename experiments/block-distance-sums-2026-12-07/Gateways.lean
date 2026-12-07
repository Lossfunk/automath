import Lean

/-- One destination with paths from both origins passing through the same gateway.
The third entry is the common gateway-to-destination distance. -/
abbrev Via := Int × Int × Int
def original (xs : List Via) (first : Bool) : Int :=
  match xs with
  | [] => 0
  | (a,b,c)::tail => (if first then a else b) + c + original tail first

def reduced (xs : List Via) (first : Bool) : Int :=
  match xs with
  | [] => 0
  | (a,b,_)::tail => (if first then a else b) + reduced tail first

theorem shared_tail_cancels (xs : List Via) :
    original xs true - original xs false = reduced xs true - reduced xs false := by
  induction xs with
  | nil => simp [original,reduced]
  | cons h t ih =>
    obtain ⟨a,b,c⟩ := h
    simp only [original,reduced,if_true, Bool.false_eq_true, if_false]
    omega

theorem one_gateway_weight (n : Nat) (a b : Int) :
    reduced (List.replicate n (a,b,0)) true -
      reduced (List.replicate n (a,b,0)) false = (n : Int)*(a-b) := by
  induction n with
  | zero => simp [reduced]
  | succ n ih =>
    simp only [List.replicate_succ,reduced,if_true,Bool.false_eq_true,if_false,Int.ofNat_succ]
    calc
      a + reduced (List.replicate n (a,b,0)) true -
        (b + reduced (List.replicate n (a,b,0)) false) =
          (a-b) + (reduced (List.replicate n (a,b,0)) true -
            reduced (List.replicate n (a,b,0)) false) := by omega
      _ = ((n:Int)+1)*(a-b) := by rw [ih, Int.add_mul]; simp [Int.one_mul]; omega

theorem propagate (root a b ga gb : Int)
    (h : b - a = gb - ga) (hr : a = root) :
    b = root + (gb - ga) := by omega

theorem bridge_difference (a b ell : Int) :
    a * ell - b * ell = ell * ((a+b)-2*b) := by
  have h : a+b - 2*b = a-b := by omega
  rw [h, Int.mul_sub, Int.mul_comm ell a, Int.mul_comm ell b]

def mass (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (w,_)::ys => w + mass ys

def moment (xs : List (Int × Int)) : Int :=
  match xs with
  | [] => 0
  | (w,p)::ys => w*p + moment ys

def front (xs : List (Int × Int)) (origin : Int) : Int :=
  match xs with
  | [] => 0
  | (w,p)::ys => w*(p-origin) + front ys origin

def back (xs : List (Int × Int)) (origin circumference : Int) : Int :=
  match xs with
  | [] => 0
  | (w,p)::ys => w*(circumference+origin-p) + back ys origin circumference

theorem front_moments (xs : List (Int × Int)) (origin : Int) :
    front xs origin = moment xs - origin * mass xs := by
  induction xs with
  | nil => simp [front,moment,mass]
  | cons h t ih => rcases h with ⟨w,p⟩; simp only [front,moment,mass]; rw [ih, Int.mul_sub, Int.mul_add, Int.mul_comm w origin]; omega

theorem back_moments (xs : List (Int × Int)) (origin circumference : Int) :
    back xs origin circumference = (circumference+origin) * mass xs - moment xs := by
  induction xs with
  | nil => simp [back,moment,mass]
  | cons h t ih => rcases h with ⟨w,p⟩; simp only [back,moment,mass]; rw [ih, Int.mul_sub, Int.mul_comm w (circumference+origin), Int.mul_add (circumference+origin) w (mass t)]; omega

theorem half_circle_split (s c : Int) :
    min s (c-s) = if 2*s ≤ c then s else c-s := by
  by_cases h : 2*s ≤ c
  · rw [if_pos h]; exact Int.min_eq_left (by omega)
  · rw [if_neg h]; exact Int.min_eq_right (by omega)

theorem advancing_threshold (lo hi target c : Int) (h : lo ≤ hi)
    (accepted : 2*(target-lo) ≤ c) : 2*(target-hi) ≤ c := by omega

#print axioms shared_tail_cancels
#print axioms one_gateway_weight
#print axioms propagate
#print axioms bridge_difference
#print axioms front_moments
#print axioms back_moments
#print axioms half_circle_split
#print axioms advancing_threshold
