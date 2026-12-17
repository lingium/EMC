module

public import FixK.System
public import SharpTailMatching.Matching.Sparse

/-!
# Location of the two critical ground sizes

Pairing opposite Pascal increments of the star yields the upper bound
`2 c < 2 k t + t` at the first crossing. Counting the tail of the star
at the crossing gives a positive lower bound for the excess over `k t`.
-/

@[expose] public section

open Finset LargeKT SharpTailMatching.Matching

namespace FixK

namespace CrossingEstimates

variable {k t n c : ℕ}

/-- Convexity of the binomial coefficient on the nonnegative integers. -/
private theorem midpoint {x y a r : ℕ} (hr : 1 ≤ r) (h : 2*a ≤ x+y) :
    2*a.choose r ≤ x.choose r + y.choose r := by
  wlog hxy : x ≤ y generalizing x y
  · rw [add_comm]
    exact this (by omega) (by omega)
  by_cases hx : a ≤ x
  · have := Nat.choose_le_choose r hx
    have := Nat.choose_le_choose r (hx.trans hxy)
    omega
  let d := a-x
  have he : x+d = a := by unfold d; omega
  have ha : a+d ≤ y := by unfold d; omega
  have h₁ := choose_difference_upper x d (r-1)
  have h₂ := choose_difference_lower a d (r-1)
  rw [Nat.sub_add_cancel hr, he] at h₁
  rw [Nat.sub_add_cancel hr] at h₂
  have := Nat.mul_le_mul_left d (Nat.choose_le_choose (r-1) (Nat.sub_le a 1))
  have := Nat.choose_le_choose r ha
  have := Nat.choose_le_choose r (Nat.le_add_right a d)
  omega

private theorem increments (x d : ℕ) (hk : 1 ≤ k) :
    (x+d).choose k = x.choose k + ∑ i ∈ range d, (x+i).choose (k-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, ← add_assoc, pascal _ hk, ih]
    omega

theorem upper_crossing (hk : 2 ≤ k) (ht : 2 ≤ t) (hc : Crossing k t c) :
    2*c < 2*(k*t)+t := by
  have hkt := Nat.mul_le_mul_right t hk
  have hl := hc.lower
  have hpos : 1 ≤ k*t := by omega
  have he := Nat.add_one_mul_choose_eq (k*t-1) (k-1)
  rw [Nat.sub_add_cancel hpos, Nat.sub_add_cancel (by omega : 1 ≤ k), mul_assoc,
    mul_comm _ k] at he
  have htop := Nat.eq_of_mul_eq_mul_left (by omega : 0 < k) he
  have hp := pascal (k*t-1) (by omega : 1 ≤ k)
  rw [Nat.sub_add_cancel hpos] at hp
  have hcl : clique k t = (t-1)*(k*t-1).choose (k-1) := by
    rw [clique, Nat.sub_mul, Nat.one_mul]
    omega
  let f (i : ℕ) := (c-t+i).choose (k-1)
  have hstar : star (c-1) k t = ∑ i ∈ range (t-1), f i := by
    have hi := increments (c-t) (t-1) (by omega : 1 ≤ k)
    rw [show c-t+(t-1) = c-1 by omega] at hi
    rw [LargeKT.star, show c-1-(t-1) = c-t by omega, hi, Nat.add_sub_cancel_left]
  by_contra! h
  have hsum (i) (hi : i ∈ range (t-1)) :
      2*(k*t-1).choose (k-1) ≤ f i + f (t-1-1-i) := by
    have := mem_range.mp hi
    exact midpoint (by omega) (by omega)
  have hh := sum_le_sum hsum
  rw [sum_add_distrib, sum_range_reflect, sum_const, card_range, smul_eq_mul,
    mul_left_comm (t-1) 2, ← hcl, ← hstar] at hh
  have := hc.before
  omega

def factor (k : ℕ) := k.factorial * (k+1)^(k-1)

theorem factor_pos (k : ℕ) : 0 < factor k :=
  Nat.mul_pos (Nat.factorial_pos _) (by positivity)

private theorem lower_power (hk : 2 ≤ k) (ht : 2 ≤ t)
    (ha : k*t-t+1 ≤ n) : t^k ≤ k.factorial * n.choose k := by
  have hkt := Nat.mul_le_mul_right t hk
  have hx : t ≤ n+1-k := by
    have hmul : k-2 ≤ (k-2)*t := Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_mul] at hmul
    omega
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left hx k).trans (Nat.pow_sub_le_descFactorial ..)

private theorem step_bound (hk : 2 ≤ k) (ht : 2 ≤ t) (hc : Crossing k t c) :
    (c-1).choose (k-1) ≤ (k+1)^(k-1) * t^(k-1) := by
  have := upper_crossing hk ht hc
  have h : c-1 ≤ (k+1)*t := by rw [Nat.add_mul, one_mul]; omega
  rw [← mul_pow]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left h _)

/-- The excess of either critical size over kt grows at least linearly. -/
theorem excess (hk : 2 ≤ k) (ht : 2 ≤ t) (hc : Crossing k t c)
    (hside : n = c-1 ∨ n = c) (hbig : 4 * factor k ≤ t) :
    t ≤ 2 * factor k * (n-k*t) := by
  have hkt := Nat.mul_le_mul_right t hk
  have hl := hc.lower
  have he : k*t-1 + (c-(k*t-1)) = c := by omega
  have hstep := choose_difference_upper (k*t-1) (c-(k*t-1)) (k-1)
  rw [he, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hstep
  have hafter := hc.after
  unfold LargeKT.star clique at hafter
  have hm := Nat.choose_le_choose k (Nat.sub_le c (t-1))
  have hd : (c-(t-1)).choose k ≤ (n-k*t+2) * (c-1).choose (k-1) := by
    have hle := Nat.mul_le_mul_right ((c-1).choose (k-1))
      (by omega : c-(k*t-1) ≤ n-k*t+2)
    omega
  have hbase := lower_power hk ht (by omega : k*t-t+1 ≤ c-(t-1))
  have hx : t ≤ factor k * (n-k*t+2) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < t^(k-1) by positivity)
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
    apply hbase.trans
    apply (Nat.mul_le_mul_left _ (hd.trans (Nat.mul_le_mul_left _ (step_bound hk ht hc)))).trans
    unfold factor
    exact le_of_eq (by ring)
  rw [Nat.mul_add] at hx
  rw [Nat.mul_assoc]
  omega

private theorem tail_size (hk : 2 ≤ k) (ht : 100 ≤ t) (hc : Crossing k t c) :
    149 * (c-t).choose k ≤ 100 * clique k t := by
  have ht' : 2 ≤ t := by omega
  have hl := hc.lower
  have hkt := Nat.mul_le_mul_right t hk
  have h := upper_crossing hk ht' hc
  let x := c-t
  let d := k*t-1-x
  have he : x+d = k*t-1 := by unfold d x; omega
  have hd : 49*t ≤ 100*d := by unfold d x; omega
  have hx : 1 ≤ x := by unfold x; omega
  have hm : x.choose k ≤ t * x.choose (k-1) := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k)
    have hmul := Nat.add_one_mul_choose_eq (x-1) (k-1)
    rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel (by omega : 1 ≤ k)] at hmul
    rw [← hmul, mul_comm _ k, ← mul_assoc]
    exact Nat.mul_le_mul (by unfold x; omega) (Nat.choose_le_choose _ (Nat.sub_le ..))
  have hlow := choose_difference_lower x d (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k), he] at hlow
  have hle := Nat.mul_le_mul_left 49 hm
  rw [← Nat.mul_assoc] at hle
  have hcomp := hle.trans (Nat.mul_le_mul_right _ hd)
  rw [Nat.mul_assoc] at hcomp
  have hu := Nat.choose_le_choose k (show x ≤ k*t-1 by omega)
  change 149*x.choose k ≤ 100*(k*t-1).choose k
  omega

theorem ambient_size (hk : 2 ≤ k) (ht : 100 ≤ t) (hc : Crossing k t c)
    (hn : n ≤ c) (hbig : 100 * factor k ≤ t) :
    10 * n.choose k ≤ 17 * clique k t := by
  have hl := hc.lower
  have ht' : 2 ≤ t := by omega
  have hkt := Nat.mul_le_mul_right t hk
  have hrow : 100*(c-1).choose (k-1) ≤ clique k t := by
    apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos k)
    calc
      _ ≤ k.factorial * (100*((k+1)^(k-1)*t^(k-1))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (step_bound hk ht' hc))
      _ = (100 * factor k) * t^(k-1) := by unfold factor; ring
      _ ≤ t * t^(k-1) := Nat.mul_le_mul_right _ hbig
      _ = t^k := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
      _ ≤ _ := lower_power hk ht' (by omega)
  have htail := tail_size hk ht hc
  have hstar := hc.before
  rw [LargeKT.star, show c-1-(t-1) = c-t by omega] at hstar
  have hp := pascal (c-1) (by omega : 1 ≤ k)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at hp
  have := Nat.choose_le_choose k hn
  omega

end CrossingEstimates

open CrossingEstimates

/-- Both bounds hold at both critical sizes, with constants depending only on rank. -/
theorem crossing_bounds (k : ℕ) (hk : 2 ≤ k) :
    ∃ P T : ℕ, 0 < P ∧ ∀ s : System, s.k = k → T ≤ s.t →
      10*s.b.n.choose s.k ≤ 17*clique s.k s.t ∧ s.t ≤ P*(s.b.n-s.k*s.t) := by
  refine ⟨2 * factor k, 100 + 100 * factor k, Nat.mul_pos (by decide) (factor_pos k), ?_⟩
  rintro s rfl ht
  have hs := s.b.side
  exact ⟨ambient_size hk (by omega) s.b.cross (by omega) (by omega),
    excess hk s.b.ht s.b.cross hs (by omega)⟩

end FixK
