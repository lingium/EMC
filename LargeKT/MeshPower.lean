module

public import LargeKT.BandTransfer
public import Mathlib.Analysis.PSeries

/-! Polynomial window mesh. Write x = (j+1)^(1/8). Block means are
of order x^64, the path tolerance is of order x^35, and squared translation
costs are summable in j. -/

@[expose] public section

open Finset Filter Topology

namespace LargeKT.Bridge

noncomputable section

def root (j : ℕ) : ℝ := ((j : ℝ) + 1) ^ (1/8 : ℝ)

theorem root_ge (j : ℕ) : 1 ≤ root j :=
  Real.one_le_rpow (by simp) (by norm_num)

theorem root_pos (j : ℕ) : 0 < root j := zero_lt_one.trans_le (root_ge _)

theorem root_mono : Monotone root :=
  fun _ _ h => Real.rpow_le_rpow (by positivity)
    (add_le_add (Nat.cast_le.mpr h) le_rfl) (by norm_num)

theorem root_pow (j : ℕ) : (root j)^8 = (j : ℝ) + 1 := by
  unfold root
  rw [← Real.rpow_mul_natCast (by positivity)]
  norm_num

def tailWeight (j : ℕ) := 1 / (root j)^10

theorem weight_pos (j : ℕ) : 0 < tailWeight j := one_div_pos.mpr (pow_pos (root_pos _) _)

theorem weight_summable : Summable tailWeight := by
  apply ((Real.summable_one_div_nat_add_rpow 1 (5/4)).mpr (by norm_num)).congr
  intro j
  rw [tailWeight, root, ← Real.rpow_mul_natCast (by positivity), abs_of_pos (by positivity)]
  norm_num

def massBound := ∑' j, tailWeight j

theorem massBound_pos : 0 < massBound :=
  weight_summable.tsum_pos (fun _ => (weight_pos _).le) 0 (weight_pos 0)

theorem weight_sum (m : ℕ) : ∑ i : Fin m, tailWeight i ≤ massBound := by
  rw [Fin.sum_univ_eq_sum_range]
  exact weight_summable.sum_le_tsum _ (fun _ _ => (weight_pos _).le)

theorem small_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ J : ℕ, ∀ m : ℕ, ∑ i : Fin m, (if J ≤ i.val then tailWeight i else 0) ≤ ε := by
  have ht : Tendsto (fun n => ∑ i ∈ range n, tailWeight i) atTop (𝓝 massBound) :=
    weight_summable.hasSum.tendsto_sum_nat
  obtain ⟨J, hj⟩ := (ht.eventually_const_lt (sub_lt_self _ hε)).exists
  refine ⟨J, fun m => ?_⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => if J ≤ i then tailWeight i else 0)]
  by_cases h : J ≤ m
  · have hs := weight_summable.sum_le_tsum (range m) (fun _ _ => (weight_pos _).le)
    have he : {i ∈ range m | J ≤ i} = range m \ range J := by
      ext; simp
    rw [← sum_filter, he, sum_sdiff_eq_sub (range_mono h)]
    change _ ≤ massBound at hs
    linarith
  · rw [sum_eq_zero (fun i hi => ite_eq_right (show ¬ J ≤ i by
        have := mem_range.mp hi; omega))]
    exact hε.le

private theorem drift_step (j : ℕ) : root (j+1)^35 ≤ root j^35 + 80 * root j^27 := by
  have hle := root_mono (Nat.le_succ j)
  have hp := root_pos j
  have hpp := root_pos (j+1)
  have ha : root (j+1)^40 = ((j:ℝ)+2)^5 := by
    rw [show 40 = 8*5 from rfl, pow_mul, root_pow, Nat.cast_add, Nat.cast_one]
    ring
  have hb : root j^40 = ((j:ℝ)+1)^5 := by rw [show 40 = 8*5 from rfl, pow_mul, root_pow]
  have hc : root j^32 = ((j:ℝ)+1)^4 := by rw [show 32 = 8*4 from rfl, pow_mul, root_pow]
  have he : ((j:ℝ)+2)^5 - ((j:ℝ)+1)^5 ≤ 80*((j:ℝ)+1)^4 := by
    have h : 0 ≤ 80*((j:ℝ)+1)^4 - (((j:ℝ)+2)^5 - ((j:ℝ)+1)^5) := by
      ring_nf
      positivity
    linarith
  apply (mul_le_mul_iff_left₀ (pow_pos hp 5)).mp
  calc
    _ ≤ root (j+1)^35 * root (j+1)^5 := by gcongr
    _ = root (j+1)^40 := by rw [← pow_add]
    _ ≤ root j^40 + 80 * root j^32 := by rw [ha,hb,hc]; linarith
    _ = _ := by ring

theorem drift_sum (i J : ℕ) :
    root i^35 ≤ root J^35 + 80 * ∑ j ∈ range i, (if J ≤ j then root j^27 else 0) := by
  induction i with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, add_zero]
    exact pow_le_pow_left₀ (root_pos _).le (root_mono (Nat.zero_le _)) _
  | succ i ih =>
    rw [sum_range_succ]
    by_cases hi : J ≤ i
    · rw [ite_eq_left hi]
      linarith [drift_step i]
    apply le_add_of_le_of_nonneg (pow_le_pow_left₀ (root_pos _).le (root_mono (by omega)) _)
    have h0 (j) : 0 ≤ if J ≤ j then root j^27 else 0 := by
      split
      · exact pow_nonneg (root_pos _).le _
      · exact le_rfl
    exact mul_nonneg (by norm_num) (add_nonneg (sum_nonneg (fun j _ => h0 j)) (h0 i))

end

end LargeKT.Bridge
