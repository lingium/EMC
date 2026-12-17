module

public import LargeKT.Cancelled
public import Common.Star

/-! The variance estimate specialized to the ground set outside a star. -/

@[expose] public section

open Finset

namespace LargeKT

variable {n k t : ℕ} {H : Edge} {F : Family}

theorem star_slice_size (hk : 2 ≤ k) (ht : 1000 ≤ t) (hn : k * t ≤ n)
    (hH : H ⊆ range n) (hh : #H = t - 1) :
    (t / 2 - 1) * k ≤ #(range n \ H) - k := by
  have h1 := Nat.mul_le_mul_left (t - t / 2) hk
  rw [Nat.mul_two, Nat.sub_mul, Nat.mul_comm t k] at h1
  have h2 := Nat.mul_le_mul_right k (show 1 ≤ t / 2 by omega)
  rw [Nat.one_mul] at h2
  rw [tail_ground_card hH, hh, Nat.sub_mul, Nat.one_mul]
  omega

theorem small_star_variance (hk : 2 ≤ k) (ht : 1000 ≤ t) (hn : k * t ≤ n)
    (hH : H ⊆ range n) (hh : #H = t - 1)
    (hsmall : (t : ℝ) * mass ((range n \ H).powersetCard k) F ≤ 1 / 1000) :
    let Q := range n \ H
    let S := Q.powersetCard k
    sqMean S (kernel Q k ((t / 2 - 1 : ℕ) : ℝ) (centered S F)) ≤ mass S F / 100 := by
  let Q := range n \ H
  let S := Q.powersetCard k
  let β := mass S F
  let d := t / 2 - 1
  have hd : 250 ≤ d := by unfold d; omega
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : (d : ℝ) ≤ t := Nat.cast_le.mpr (by unfold d; omega)
  have hpos : (250 : ℝ) ≤ d := by exact_mod_cast hd
  have he : (d : ℝ) * β ≤ 1 / 1000 := (mul_le_mul_of_nonneg_right hle hβ).trans hsmall
  have hc : 2 / (d : ℝ) ≤ 2 / 250 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hpos
  have hsum : 2 / (d : ℝ) + d * β ≤ 1 / 100 := by linarith
  apply (sparse_variance_bound hk (show 1 ≤ d by omega) (star_slice_size hk ht hn hH hh) F).trans
  exact (mul_le_mul_of_nonneg_right hsum hβ).trans_eq (by ring)

end LargeKT
