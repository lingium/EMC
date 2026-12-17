module

public import LargeKT.Initial
public import LargeKT.SmallClique

/-! Removing the terminal vertices with small links. -/

@[expose] public section

open Finset

namespace LargeKT

variable {F : Family} {u v N n k t : ℕ}

private theorem weak_layers (hk : 1 ≤ k) (hv : v ≤ N)
    (h : ∀ i, v ≤ i → i < N → 10 * #(lastLink F i k) ≤ i.choose (k - 1)) :
    9 * (N.choose k - v.choose k) ≤ 10 * #(slice N k \ F) := by
  have h1 : 10 * #(slice N k ∩ F) + v.choose k ≤ 10 * v.choose k + N.choose k := by
    induction N, hv using Nat.le_induction with
    | base =>
      have hb := card_le_card (inter_subset_left (s₁ := slice v k) (s₂ := F))
      rw [card_slice] at hb
      omega
    | succ m hm ih =>
      have hstep := h m hm (Nat.lt_succ_self m)
      have hprev := ih (fun i hi hi' => h i hi (Nat.lt_succ_of_lt hi'))
      rw [count_layer F m hk, pascal m hk]
      omega
  have hid := card_sdiff_add_card_inter (slice N k) F
  rw [card_slice] at hid
  omega

private theorem choose_growth (hk : 1 ≤ k) (hv : v ≤ N) :
    (N - v) * (v.choose k * k) ≤ (N.choose k - v.choose k) * N := by
  have hb : (N - v) * v.choose (k - 1) ≤ N.choose k - v.choose k := by
    induction N, hv using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hl := Nat.choose_le_choose (k - 1) hm
      have hm' := Nat.choose_le_choose k hm
      rw [show m + 1 - v = m - v + 1 by omega, Nat.add_mul, Nat.one_mul, pascal m hk]
      omega
  have h := Nat.choose_succ_right_eq v (k - 1)
  rw [Nat.sub_add_cancel hk] at h
  rw [h, ← mul_assoc]
  exact Nat.mul_le_mul hb (by omega)

theorem peel_vertices (hk : 2 ≤ k) (ht : 2 ≤ t) (hN : N = k * t - 1)
    (hβ : defect F N k ≤ 1/100) :
    ∃ u < N, u.choose (k - 1) < 10 * #(lastLink F u k) ∧
      (↑(N - (u + 1)) : ℝ) ≤ 6/5 * defect F N k * t := by
  have hkn : k ≤ N := by have := rank_bounds hk ht; omega
  have hp : (0 : ℝ) < N.choose k := Nat.cast_pos.mpr (Nat.choose_pos hkn)
  have hD : defect F N k * N.choose k = #(slice N k \ F) := div_mul_cancel₀ _ hp.ne'
  have hD' : 100 * #(slice N k \ F) ≤ N.choose k := by
    have he := mul_le_mul_of_nonneg_right hβ hp.le
    exact_mod_cast (show 100 * (#(slice N k \ F) : ℝ) ≤ N.choose k by linarith)
  let S := (range N).filter fun i => i.choose (k - 1) < 10 * #(lastLink F i k)
  have hS : S.Nonempty := by
    by_contra h
    have hl := weak_layers (F := F) (by omega : 1 ≤ k) (Nat.zero_le N) (by
      intro i _ hi
      exact le_of_not_gt fun hi' => h ⟨i, mem_filter.mpr ⟨mem_range.mpr hi, hi'⟩⟩)
    rw [Nat.choose_eq_zero_of_lt (by omega : 0 < k)] at hl
    have := Nat.choose_pos hkn
    omega
  let u := S.max' hS
  obtain ⟨hu, hstrong⟩ := mem_filter.mp (show u ∈ S from S.max'_mem hS)
  have hv := mem_range.mp hu
  refine ⟨u, hv, hstrong, ?_⟩
  have hweak := weak_layers (F := F) (by omega : 1 ≤ k) (show u + 1 ≤ N from hv) (by
    intro i hi hi'
    apply le_of_not_gt
    intro h
    have hle : i ≤ u := S.le_max' i (mem_filter.mpr ⟨mem_range.mpr hi', h⟩)
    omega)
  have hlarge : 98 * N.choose k ≤ 100 * (u + 1).choose k := by omega
  have hdiff := choose_growth (by omega : 1 ≤ k) (show u + 1 ≤ N from hv)
  have hc : 5 * (N - (u + 1)) * N.choose k ≤ 6 * #(slice N k \ F) * t := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < k by omega)
    have h1 := Nat.mul_le_mul_left ((N - (u + 1)) * k) hlarge
    have h2 := Nat.mul_le_mul_right N hweak
    have h3 := Nat.mul_le_mul_left (#(slice N k \ F)) (show N ≤ k * t by omega)
    have h4 := Nat.choose_le_choose k hv
    nlinarith only [h1, h2, h3, hdiff, Nat.zero_le (#(slice N k \ F) * t * k)]
  have he : 5 * (↑(N - (u + 1)) : ℝ) * N.choose k ≤
      6 * (#(slice N k \ F) : ℝ) * t := by exact_mod_cast hc
  rw [← hD] at he
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith

end LargeKT
