module

public import LargeKT.Return

/-! Convergence of the energy measure to a unit jump controls the price
error at the fixed initial segment of length t. -/

@[expose] public section

open Filter Topology Finset

namespace LargeKT

noncomputable section

def unitTest (x : ℝ) := min 1 |x - 1|

def unitCost (x : ℝ) := jumpEnergy x * unitTest x

def unitGap (N t : ℕ) (w : ℕ → ℝ) :=
  (∑ i ∈ range N, unitCost (w i)) / (t : ℝ)

theorem unitCost_nonneg (x : ℝ) : 0 ≤ unitCost x :=
  mul_nonneg (jumpEnergy_nonneg _) (le_min zero_le_one (abs_nonneg _))

private theorem small_cost {x : ℝ} (hx : x ≤ 1 / 2) : jumpEnergy x ≤ 2 * unitCost x := by
  have hu : 1 / 2 ≤ unitTest x := le_min (by norm_num) (by linarith [neg_le_abs (x-1)])
  unfold unitCost
  linarith [mul_le_mul_of_nonneg_left hu (jumpEnergy_nonneg x)]

private theorem large_cost {x : ℝ} (hx : 1 / 2 < x) :
    |jumpEnergy x - 1| ≤ 8 * unitCost x ∧ jumpEnergy (x - 1) ≤ 8 * unitCost x := by
  have hp : 0 ≤ x := by linarith
  by_cases hx' : x ≤ 1
  · have he : jumpEnergy x = x^2 := by
      rw [jumpEnergy, abs_of_nonneg hp, min_eq_left (by nlinarith)]
    have hu : unitTest x = 1 - x := by
      rw [unitTest, abs_of_nonpos (by linarith : x-1 ≤ 0), min_eq_right (by linarith)]
      ring
    have hl : 1/4 ≤ x^2 := by nlinarith
    have hw : 2 * (1-x) ≤ 8 * unitCost x := by
      rw [unitCost, he, hu]
      linarith [mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr hx')]
    constructor
    · rw [he, abs_le]
      constructor <;> nlinarith
    · exact (min_le_left ..).trans (by nlinarith)
  · have he : jumpEnergy x = x := by
      rw [jumpEnergy, abs_of_nonneg hp, min_eq_right (by nlinarith)]
    have hu : |x-1| ≤ 8 * unitCost x := by
      rw [unitCost, he, unitTest, abs_of_nonneg (by linarith : 0 ≤ x-1)]
      rcases le_total 1 (x-1) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; nlinarith
    exact ⟨by rwa [he], (min_le_right ..).trans hu⟩

private def largeJump (x : ℝ) : ℝ := if 1/2 < x then 1 else 0

private theorem largeJump_error (x : ℝ) : |jumpEnergy x - largeJump x| ≤ 8 * unitCost x := by
  unfold largeJump
  split
  · exact (large_cost ‹_›).1
  · rename_i h
    rw [sub_zero, abs_of_nonneg (jumpEnergy_nonneg _)]
    linarith [small_cost (le_of_not_gt h), unitCost_nonneg x]

private theorem unitCost_step (x : ℝ) (z : ℝ) (hz : z = 0 ∨ z = 1) :
    jumpEnergy (x - z) ≤ 8 * unitCost x + 2 * |largeJump x - z| := by
  unfold largeJump
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := large_cost h
    rcases hz with rfl | rfl
    · rw [sub_zero, sub_zero, abs_one]
      linarith [le_abs_self (jumpEnergy x-1)]
    · simpa
  · rename_i h
    have h1 := small_cost (le_of_not_gt h)
    have h2 := unitCost_nonneg x
    rcases hz with rfl | rfl
    · simp only [sub_zero, abs_zero, mul_zero, add_zero]
      linarith
    · norm_num
      have h3 : |x| ≤ jumpEnergy x + 1 := by
        rw [jumpEnergy]
        rcases le_total (x^2) |x| with h' | h'
        · rw [min_eq_left h']
          rw [abs_le]
          constructor <;> nlinarith [sq_nonneg (x+1), sq_nonneg (x-1)]
        · rw [min_eq_right h']; linarith
      exact (min_le_right ..).trans (by linarith [abs_sub x 1, abs_one (α := ℝ)])

private theorem nested_cuts {N t : ℕ} {w : ℕ → ℝ} (hw : Antitone w) (ht : t ≤ N) :
    ∑ i ∈ range N, |largeJump (w i) - (if i < t then 1 else 0)| =
      |(∑ i ∈ range N, largeJump (w i)) - t| := by
  have he : ∑ i ∈ range N, (if i < t then (1 : ℝ) else 0) = t := by
    have he' : {i ∈ range N | i < t} = range t := by ext; simp; omega
    rw [sum_boole, he', card_range]
  conv_rhs => rw [← he, ← sum_sub_distrib]
  by_cases h : ∀ i < t, 1/2 < w i
  · have hpos (i : ℕ) : 0 ≤ largeJump (w i) - if i < t then 1 else 0 := by
      unfold largeJump
      split_ifs <;> norm_num
      grind
    rw [abs_of_nonneg (sum_nonneg (fun i _ => hpos i))]
    exact sum_congr rfl (fun i _ => abs_of_nonneg (hpos i))
  · push Not at h
    obtain ⟨j, hj, hj'⟩ := h
    have hneg (i : ℕ) : largeJump (w i) - (if i < t then 1 else 0) ≤ 0 := by
      by_cases h : i < t
      · rw [ite_eq_left h, largeJump]; split <;> norm_num
      · have hi := (hw (show j ≤ i by omega)).trans hj'
        rw [largeJump, ite_eq_right (not_lt.mpr hi), ite_eq_right h, sub_zero]
    rw [abs_of_nonpos (sum_nonpos (fun i _ => hneg i)), ← sum_neg_distrib]
    exact sum_congr rfl (fun i _ => abs_of_nonpos (hneg i))

theorem unit_profile_bound {N t : ℕ} {w : ℕ → ℝ} (hw : Antitone w) (ht : t ≤ N)
    (hp : 0 < t) :
    priceError N t (stepError t w) ≤ 24 * unitGap N t w + 2 * |priceError N t w - 1| := by
  let G := ∑ i ∈ range N, unitCost (w i)
  let W := ∑ i ∈ range N, jumpEnergy (w i)
  let L := ∑ i ∈ range N, largeJump (w i)
  have h₁ : |W-L| ≤ 8 * G := by
    unfold W L G
    rw [← sum_sub_distrib, mul_sum]
    exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => largeJump_error (w i))
  have h₂ : |L - t| ≤ 8 * G + |W - t| := by
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le L W _).trans (add_le_add h₁ le_rfl)
  have he := sum_le_sum (s := range N) (fun i _ =>
    unitCost_step (w i) (if i < t then 1 else 0) (by split <;> simp))
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, nested_cuts hw ht] at he
  let A := ∑ i ∈ range N, jumpEnergy (stepError t w i)
  change A ≤ 8 * G + 2 * |L - t| at he
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr hp
  change A / t ≤ 24 * (G / t) + 2 * |W/t - 1|
  rw [div_sub_one ht'.ne', abs_div, abs_of_pos ht', ← mul_div_assoc, ← mul_div_assoc,
    ← add_div, div_le_div_iff_of_pos_right ht']
  linarith

end

end LargeKT
