module

public import LargeKT.Asymmetric
public import LargeKT.LinearEnergy
public import Mathlib.Analysis.Real.Sqrt

/-!
# Simultaneous density control in two halves

Use the cross-rank variance bound for the sparse family with low point degrees,
and the mean for the other family. Combine the costs of both halves in one uniform
average to select complementary blocks, allowing zero initial density.
-/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q U : Edge} {k r s : ℕ} {D Z : Family}

private theorem half_linear_estimate (hk : 3 ≤ k) (hQ : 2 * k ≤ #Q)
    (hD : density Q k D ≤ 1 / 10 ^ 30)
    (hdeg : ∀ i ∈ Q, pointDensity Q k D i ≤ 1 / 10 ^ 30) :
    sqMean (Q.powersetCard k) (linearPart Q k D) ≤ density Q k D / 10 ^ 8 := by
  let β := density Q k D
  have hβ : 0 ≤ β := mass_nonneg ..
  have hsmall : 288 * (β + (1 / 10 ^ 30) ^ 2) ≤ (1 / 10 ^ 8 : ℝ) ^ 3 := by
    change β ≤ _ at hD
    linarith
  have h := linearPart_energy_bound (by omega) hQ D hdeg hD
  apply (pow_le_pow_iff_left₀ (sqMean_nonneg_slice _ _) (div_nonneg hβ (by norm_num))
    (by decide : 3 ≠ 0)).mp
  refine h.trans ?_
  change 288 * β ^ 3 * (β + (1 / 10 ^ 30) ^ 2) ≤ (β / 10 ^ 8) ^ 3
  exact le_trans (by ring_nf; exact le_rfl)
    (show 288 * (β + (1 / 10 ^ 30) ^ 2) * β ^ 3 ≤ (β / 10 ^ 8) ^ 3 from
      (mul_le_mul_of_nonneg_right hsmall (pow_nonneg hβ 3)).trans_eq (by ring))

private def halfCost (k s : ℕ) (β : ℝ) (D Z : Family) (U : Edge) :=
  100 * s / β * (density U k D - β) ^ 2 + 10 * density U (k - 1) Z

private theorem halfCost_nonneg (k s : ℕ) (hβ : 0 ≤ density Q k D) (Z : Family) (U : Edge) :
    0 ≤ halfCost k s (density Q k D) D Z U :=
  add_nonneg (mul_nonneg (div_nonneg (by positivity) hβ) (sq_nonneg _))
    (mul_nonneg (by norm_num) (mass_nonneg ..))

private theorem scaled_variance_budget {β e d s : ℝ}
    (hβ : 0 ≤ β) (he : e ≤ β / 10 ^ 8) (hd : 10 ^ 8 ≤ d) (hs : 0 ≤ s) (hsd : s ≤ 4 * d) :
    100 * s / β * (2 * (e / d + β / d ^ 2)) ≤ 1 / 4 := by
  rcases hβ.eq_or_lt with h0 | hp
  · rw [← h0, div_zero, zero_mul]
    norm_num
  have hd0 : 0 < d := by linarith
  have h2 : β / d ^ 2 ≤ (β / 10 ^ 8) / d := by
    rw [sq, ← div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left hβ (by positivity) hd) hd0.le
  have h3 := div_le_div_of_nonneg_right he hd0.le
  have h4 : 2 * (e / d + β / d ^ 2) ≤ 4 * ((β / 10 ^ 8) / d) := by linarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 100 * s / β)).trans ?_
  field_simp
  linarith

private theorem halfCost_average (hk : 3 ≤ k) (hs : 10 ^ 30 ≤ s)
    (hsize : #Q = k * s) (hr : 2 ≤ r) (hds : s / 3 * k ≤ #Q - r) (hkr : k + r ≤ #Q)
    (hD : density Q k D ≤ 1 / 10 ^ 30)
    (hdeg : ∀ i ∈ Q, pointDensity Q k D i ≤ 1 / 10 ^ 30)
    (hZ : density Q (k - 1) Z ≤ 1 / 10 ^ 20) :
    av (Q.powersetCard r) (fun A => halfCost k s (density Q k D) D Z (Q \ A)) ≤ 1 / 2 := by
  let β := density Q k D
  let d := s / 3
  have hd : 1 ≤ d := by unfold d; omega
  have hd' : (10 : ℝ) ^ 8 ≤ (d : ℝ) := by
    exact_mod_cast (show 10 ^ 8 ≤ d by unfold d; norm_num at hs ⊢; omega)
  have hsd : (s : ℝ) ≤ 4 * (d : ℝ) := by
    exact_mod_cast (show s ≤ 4 * d by unfold d; norm_num at hs; omega)
  have hQ : 2 * k ≤ #Q := by
    rw [hsize, Nat.mul_comm 2]
    exact Nat.mul_le_mul_left k (by omega)
  have hβ : 0 ≤ β := mass_nonneg ..
  have h1 := half_linear_estimate hk hQ hD hdeg
  have hv := asymmetric_variance (by omega : 2 ≤ k) hr hd hds hkr D
  have hb := (mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 100 * s / β)).trans
    (scaled_variance_budget hβ h1 hd' (Nat.cast_nonneg _) hsd)
  have hz : av (Q.powersetCard r) (fun E => density (Q \ E) (k - 1) Z) = density Q (k - 1) Z := by
    have h := kernel_mean (Q := Q) (r := r) (s := k - 1) (by omega) 1
      (fun E => if E ∈ Z then 1 else 0)
    unfold kernel at h
    simpa only [one_mul, av_indicator, density] using h
  unfold halfCost
  rw [av_add, av_smul, av_smul, hz]
  change 100 * s / β * sqMean (Q.powersetCard r) (fun E => density (Q \ E) k D - β) +
    10 * density Q (k - 1) Z ≤ 1 / 2
  linarith


private theorem halfCost_control (hkQ : k ≤ #Q) (hs : 0 < s) (hU : U ⊆ Q)
    (hcost : halfCost k s (density Q k D) D Z U ≤ 1) :
    density U k D ≤ density Q k D + (1 / 10) * Real.sqrt (density Q k D) / Real.sqrt s ∧
      density U (k - 1) Z ≤ 1 / 10 := by
  let β := density Q k D
  have hβ : 0 ≤ β := mass_nonneg ..
  have hs' : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  change 100 * s / β * (density U k D - β) ^ 2 + 10 * density U (k - 1) Z ≤ 1 at hcost
  have hpos : 0 ≤ 100 * s / β * (density U k D - β) ^ 2 := by positivity
  have hz : 0 ≤ density U (k - 1) Z := mass_nonneg ..
  refine ⟨?_, by linarith⟩
  change density U k D ≤ β + 1 / 10 * Real.sqrt β / Real.sqrt s
  rcases hβ.eq_or_lt with h0 | hp
  · have hden : (0 : ℝ) < #(Q.powersetCard k) :=
      Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty hkQ))
    have h0' : (#(Q.powersetCard k ∩ D) : ℝ) / #(Q.powersetCard k) = 0 := h0.symm
    have hc := (div_eq_zero_iff.mp h0').resolve_right hden.ne'
    have hsub : (U.powersetCard k ∩ D) ⊆ (Q.powersetCard k ∩ D) :=
      inter_subset_inter_right (powersetCard_mono hU)
    have hu : #(U.powersetCard k ∩ D) = 0 :=
      Nat.eq_zero_of_le_zero ((card_le_card hsub).trans_eq (Nat.cast_eq_zero.mp hc))
    rw [← h0]
    simp [density, mass, hu]
  have h1 : 100 * s / β * (density U k D - β) ^ 2 ≤ 1 := by linarith
  have h2 : (density U k D - β) ^ 2 ≤ (1 / 10 * Real.sqrt β / Real.sqrt s) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt hβ, Real.sq_sqrt hs'.le]
    rw [div_mul_eq_mul_div, div_le_one hp] at h1
    rw [le_div_iff₀ hs']
    linarith
  have h3 := (le_abs_self _).trans (sq_le_sq.mp h2)
  rw [abs_of_nonneg (by positivity : 0 ≤ 1 / 10 * Real.sqrt β / Real.sqrt s)] at h3
  linarith

/-- Select complementary grounds that support the prescribed numbers of edges. -/
theorem balanced_halves {Q : Edge} {k s : ℕ} (hk : 3 ≤ k) (hs : 10 ^ 30 ≤ s)
    (hsize : #Q = k * s) (D Z : Family) (hD : density Q k D ≤ 1 / 10 ^ 30)
    (hdeg : ∀ i ∈ Q, pointDensity Q k D i ≤ 1 / 10 ^ 30)
    (hZ : density Q (k - 1) Z ≤ 1 / 10 ^ 20) :
    ∃ A ⊆ Q, #A = k * (s / 2) ∧ ∀ U ∈ ({A, Q \ A} : Family),
      density U k D ≤ density Q k D + (1 / 10) * Real.sqrt (density Q k D) / Real.sqrt s ∧
        density U (k - 1) Z ≤ 1 / 10 := by
  let a := k * (s / 2)
  let b := k * (s - s / 2)
  have hab : a + b = #Q := by
    unfold a b
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.div_le_self s 2), hsize]
  have hda : s / 3 * k ≤ a := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left k (by omega)
  have hdb : s / 3 * k ≤ b := by
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_left k (by omega)
  have hl := Nat.le_mul_of_pos_left k (show 0 < s / 3 by omega)
  let C := halfCost k s (density Q k D) D Z
  let S := Q.powersetCard a
  have hfirst : av S C ≤ 1 / 2 := by
    rw [← av_complement_slice (show b + a = #Q by omega)]
    exact halfCost_average hk hs hsize (by omega) (by omega) (by omega) hD hdeg hZ
  have hsecond : av S (fun A => C (Q \ A)) ≤ 1 / 2 :=
    halfCost_average hk hs hsize (by omega) (by omega) (by omega) hD hdeg hZ
  have hn : S.Nonempty := slice_nonempty (by omega)
  obtain ⟨A, hA, hmin⟩ := S.exists_min_image (fun A => C A + C (Q \ A)) hn
  have hsum : C A + C (Q \ A) ≤ 1 := by
    have h := av_mono (A := S) (f := fun _ => C A + C (Q \ A))
      (g := fun B => C B + C (Q \ B)) hmin
    rw [av_const hn, av_add] at h
    linarith
  have hnonneg (U : Edge) : 0 ≤ C U := halfCost_nonneg k s (mass_nonneg ..) Z U
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hA
  refine ⟨A, hsub, hcard, ?_⟩
  intro U hU
  rcases mem_insert.mp hU with rfl | hU
  · exact halfCost_control (by omega) (by omega) hsub
      (show C U ≤ 1 by linarith [hnonneg (Q \ U)])
  · rw [mem_singleton.mp hU]
    exact halfCost_control (by omega) (by omega) (sdiff_subset ..)
      (show C (Q \ A) ≤ 1 by linarith [hnonneg A])

end

end LargeKT

