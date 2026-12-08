import MaskTree

noncomputable section
namespace MixedPaging

def countMask : List Bool → ℕ
  | [] => 0
  | x::xs => (if x then 1 else 0)+countMask xs

lemma peak_records_prefix (a m : ℚ) (xs : List Bool) (j : ℕ) (hj : j≤xs.length) :
    m*a^j / (2:ℚ)^countMask (xs.take j) ≤ peak a m xs := by
  induction xs generalizing j m with
  | nil =>
    have jj : j=0 := by simpa using hj
    subst j
    simp [countMask,peak]
  | cons b xs ih =>
    cases j with
    | zero =>
      simpa [countMask,peak] using (le_max_left m (peak a (if b then m*a/2 else m*a) xs))
    | succ j =>
      have hh : j≤xs.length := by simpa using hj
      apply le_trans _ (le_max_right m (peak a (if b then m*a/2 else m*a) xs))
      have h := ih (if b then m*a/2 else m*a) j hh
      convert h using 1
      cases b <;> simp [countMask,pow_succ,Nat.add_comm,pow_add] <;> ring

lemma block_power_le (p : ℚ) (hp : 0≤p) (d j : ℕ) (_hd : 0<d)
    (hp_d : 2 ≤ (d:ℚ)*p) :
    (2:ℚ)^(j/d) ≤ (1+p/2)^j := by
  have ha : (1:ℚ)≤1+p/2 := by linarith
  calc
    _ ≤ ((1+p/2)^d)^(j/d) := pow_le_pow_left₀ (by norm_num) (geometric_block p hp d hp_d) _
    _ = _ ^ (d*(j/d)) := by rw [pow_mul]
    _ ≤ _ := pow_le_pow_right₀ ha (Nat.mul_div_le _ _)

theorem prefix_budget (p : ℚ) (hp : 0≤p) (d j n : ℕ) (hd : 0<d)
    (hp_d : 2 ≤ (d:ℚ)*p) (xs : List Bool) (hx : xs.length=n) (hj : j≤n) :
    j/d ≤ countMask (xs.take j)+deficit p n xs := by
  by_contra! hc
  let u := deficit p n xs+1
  let s := countMask (xs.take j)
  have hq : u+s≤j/d := by dsimp [u,s]; omega
  have hun : u≤n := by
    have h0 := Nat.div_le_self j d
    omega
  have hmono := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hq
  have ht : (2:ℚ)^u ≤ peak (1+p/2) 1 xs := by
    have hk := (le_div_iff₀ (by positivity : (0:ℚ)<2^s)).2
      (show (2:ℚ)^u*2^s≤(1+p/2)^j from by
        rw [← pow_add]
        exact hmono.trans (block_power_le p hp d j hd hp_d))
    apply hk.trans
    simpa [s] using peak_records_prefix (1+p/2) 1 xs j (hx ▸ hj)
  have hx := deficit_if_cross p n u xs hun ht
  dsimp [u] at hx
  omega

/-- The adaptive stopping suffix need only certify *fewer than c* good
samples before its last rank. The corruption choices may see the mask. -/
theorem stopped_suffix_bound (p : ℚ) (hp : 0≤p) (d T c e n : ℕ) (hd : 0<d)
    (hp_d : 2 ≤ (d:ℚ)*p) (xs : List Bool) (hx : xs.length=n) (hT : T≤n)
    (hcount : T=0 ∨ countMask (xs.take (T-1))<c+e) :
    T≤1+d*(c+e+deficit p n xs) := by
  rcases hcount with h|h
  · omega
  have hh := prefix_budget p hp d (T-1) n hd hp_d xs hx (by omega)
  have hdiv : (T-1)/d < c+e+deficit p n xs := by omega
  have hmul := (Nat.div_lt_iff_lt_mul hd).1 hdiv
  rw [mul_comm] at hmul
  omega

#print axioms stopped_suffix_bound
end MixedPaging
