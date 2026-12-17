module

public import LargeKT.ResidualVariance
public import Common.LinearProjection
public import Common.Greedy

/-! Disjoint sampling of rare families with no large vertex link. -/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q : Edge} {k d : ℕ} {F : Family}

private theorem swap_formula {i j : ℕ} {A : Edge} (hi : i ∈ A) (hj : j ∉ A) :
    A.map (Equiv.swap i j).toEmbedding = insert j (A.erase i) := by
  ext x
  simp only [mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_def, mem_insert, mem_erase]
  split_ifs <;> grind

theorem linear_swap (hk : 2 ≤ k) (hq : 2*k ≤ #Q) (hdeg : ∀ i ∈ Q, pointDensity Q k F i ≤ 1/4)
    (hb : mass (Q.powersetCard k) F ≤ 1/4) : SwapBound Q k (linearPart Q k F) := by
  intro A ha i hi j hj hj'
  have hc {v} (h : v ∈ Q) := linearCoeff_bound hk hq F hdeg hb h
  have h1 := (abs_le.mp (hc ((mem_powersetCard.mp ha).1 hi))).2
  have h2 := (abs_le.mp (hc hj)).1
  rw [swap_formula hi hj']
  conv_lhs => rw [← insert_erase hi]
  rw [linearPart, linearPart, sum_insert (notMem_erase _ _),
    sum_insert (fun h => hj' (mem_erase.mp h).2)]
  linarith

theorem residual_second (Q : Edge) (k : ℕ) (F : Family) :
    SecondBound Q k (fun E => linearResidual Q k F E / 2) := by
  intro i hi j hj hij A ha u hu v hv hva
  let B := A.map (Equiv.swap u v).toEmbedding
  have hg (E : Edge) (he : E ∈ (reduced Q i j).powersetCard (k - 1)) :
      grad i j (fun D => linearResidual Q k F D / 2) E =
        ((if insert i E ∈ F then (1 : ℝ) else 0) - (if insert j E ∈ F then 1 else 0)
          - linearCoeff Q k F i + linearCoeff Q k F j) / 2 := by
    have hs := (mem_powersetCard.mp he).1
    have hie : i ∉ E := fun h => notMem_erase _ _ (mem_erase.mp (hs h)).2
    have hje : j ∉ E := fun h => notMem_erase _ _ (hs h)
    dsimp only [grad, linearResidual, centered, linearPart]
    rw [sum_insert hie, sum_insert hje]
    ring
  rw [hg A ha, hg B (swap_inside ha hu hv)]
  split_ifs <;> linarith

theorem residual_contraction (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k)
    (F : Family) :
    (d : ℝ)^2 * sqMean (Q.powersetCard k) (kernel Q k d (linearResidual Q k F)) ≤
      mass (Q.powersetCard k) F := by
  let R := linearResidual Q k F
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : 2*k ≤ #Q := by omega
  have hz : ZeroGradient Q k (fun E => R E / 2) := by
    apply zeroGradient_of_point_sums (by omega)
    intro i hi
    change ∑ E ∈ pointSlice Q k i, linearResidual Q k F E / 2 = 0
    simp_rw [div_eq_mul_inv, ← sum_mul, linearResidual_point_sum hk hq F hi, zero_mul]
  have hm : av (Q.powersetCard k) (fun E => R E / 2) = 0 := by
    simp_rw [div_eq_inv_mul, av_smul, show av _ R = _ from linearResidual_mean hk hq F, mul_zero]
  have h := high_order_contraction hk hd hsize hz (residual_second Q k F) hm
  have he : kernel Q k ((d : ℝ)^2) (fun E => R E / 2) =
      fun E => (d : ℝ) * kernel Q k d R E / 2 := by
    funext E
    simp_rw [kernel, div_eq_inv_mul, av_smul]
    ring
  have hs : sqMean (Q.powersetCard k) (fun E => (d : ℝ) * kernel Q k d R E) =
      (d : ℝ)^2 * sqMean (Q.powersetCard k) (kernel Q k d R) := by
    simp_rw [sqMean, mul_pow, av_smul]
  rw [he, sqMean_half, sqMean_half, hs] at h
  apply le_trans _ (linearResidual_sqMean hk hq F)
  exact (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 4)).mp h

theorem low_degree_variance (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d * k ≤ #Q - k)
    (hdeg : ∀ i ∈ Q, pointDensity Q k F i ≤ 1/4)
    (hb : mass (Q.powersetCard k) F ≤ 1/4) :
    sqMean (Q.powersetCard k) (kernel Q k d (centered (Q.powersetCard k) F)) ≤
      2 * (sqMean (Q.powersetCard k) (linearPart Q k F) + mass (Q.powersetCard k) F / (d : ℝ)^2) := by
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : 2*k ≤ #Q := by omega
  let S := Q.powersetCard k
  let L := linearPart Q k F
  let R := linearResidual Q k F
  let T := kernel Q k d
  have h₁ : sqMean S (T L) ≤ sqMean S L :=
    disjoint_contraction (by omega) (by omega) (by omega) hsize hsize (linear_swap hk hq hdeg hb)
      (linearPart_mean hk hq F)
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have h₂ : sqMean S (T R) ≤ mass S F / (d : ℝ)^2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact residual_contraction hk hd hsize F
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2))
  rw [sqMean, sqMean, sqMean, ← av_add, ← av_smul]
  apply av_mono
  intro E _
  have he : T (centered S F) E = T L E + T R E := by
    unfold T R L linearResidual kernel S
    rw [av_sub]
    ring
  change (T (centered S F) E)^2 ≤ 2 * ((T L E)^2 + (T R E)^2)
  rw [he]
  nlinarith [sq_nonneg (T L E - T R E)]

end

end LargeKT
