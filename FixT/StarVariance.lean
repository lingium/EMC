module

public import LargeKT.LinearEnergy
public import LargeKT.LowDegree

/-!
# Disjoint sampling at a fixed rank ratio

A sparse event on a uniform slice has a small first projection when the ratio
of ground size to rank is bounded. The second projection then gives a second
factor of contraction. We retain the constant here since the application
includes the case of only two links.
-/

@[expose] public section

open Finset LargeKT

namespace FixT

noncomputable section

variable {Q : Edge} {k d C : ℕ} {F : Family} {δ : ℝ}

/-- Conditioning on a specified point costs at most the reciprocal sampling rate. -/
theorem pointDensity_le_mul (hk : 1 ≤ k) (hQ : k ≤ #Q) (hu : #Q ≤ C * k)
    (F : Family) {i : ℕ} (hi : i ∈ Q) :
    pointDensity Q k F i ≤ (C : ℝ) * mass (Q.powersetCard k) F := by
  let A := Q.powersetCard k
  let P := pointSlice Q k i
  have ha : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty hQ))
  have hp : (0 : ℝ) < #P := by
    rw [show #P = _ from pointSlice_card hk hi]
    exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hq : (0 : ℝ) < #Q := Nat.cast_pos.mpr (by omega)
  have hc : (1 : ℝ) ≤ C * ((k : ℝ) / #Q) := by
    rw [← mul_div_assoc, le_div_iff₀ hq, one_mul]
    exact_mod_cast hu
  have hsize : (#A : ℝ) ≤ (C : ℝ) * #P := by
    rw [show (#P : ℝ) = _ from pointSlice_ratio hk hi, ← mul_assoc]
    exact le_mul_of_one_le_left ha.le hc
  have hsub : P ∩ F ⊆ A ∩ F := inter_subset_inter (filter_subset ..) (Subset.refl _)
  change (#(P ∩ F) : ℝ) / #P ≤ C * ((#(A ∩ F) : ℝ) / #A)
  rw [← mul_div_assoc, div_le_div_iff₀ hp ha]
  exact (mul_le_mul (Nat.cast_le.mpr (card_le_card hsub)) hsize ha.le (by positivity)).trans_eq
    (by ring)

private theorem small_linear_energy (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (hd : 1 ≤ d)
    (he : 288 * (δ + δ^2) ≤ (1 / (1000 * (d : ℝ)^2))^3)
    (hdeg : ∀ i ∈ Q, pointDensity Q k F i ≤ δ) (hb : mass (Q.powersetCard k) F ≤ δ) :
    (d : ℝ)^2 * sqMean (Q.powersetCard k) (linearPart Q k F) ≤
      mass (Q.powersetCard k) F / 1000 := by
  let β := mass (Q.powersetCard k) F
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hβ : 0 ≤ β := mass_nonneg _ _
  have h3 : 288 * (β + δ^2) ≤ (1 / (1000 * (d : ℝ)^2))^3 :=
    le_trans (by unfold β; linarith) he
  have h4 : (sqMean (Q.powersetCard k) (linearPart Q k F))^3 ≤
      (1 / (1000 * (d : ℝ)^2) * β)^3 := by
    apply (linearPart_energy_bound hk hQ F hdeg hb).trans
    rw [mul_pow]
    exact (le_of_eq (by unfold β; ring)).trans (mul_le_mul_of_nonneg_right h3 (pow_nonneg hβ 3))
  have h5 : sqMean (Q.powersetCard k) (linearPart Q k F) ≤
      1 / (1000 * (d : ℝ)^2) * β := by
    by_contra! h
    exact h4.not_gt (pow_lt_pow_left₀ h (by positivity) (by decide))
  refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans_eq ?_
  change _ = β / 1000
  field_simp

/-- The constant, linear, and residual parts are bounded separately. -/
private theorem three_squares (a b c : ℝ) :
    (a + b + c)^2 ≤ 25 * a^2 + 25 * b^2 + (11/10) * c^2 := by
  linarith only [sq_nonneg (a - b), sq_nonneg (10 * (a+b) - c), sq_nonneg (a+b)]

private theorem small_kernel_second (hk : 2 ≤ k) (hd : 1 ≤ d) (hsize : d*k ≤ #Q - k)
    (hδ : δ ≤ 1/4) (he : 288 * (δ + δ^2) ≤ (1 / (1000 * (d : ℝ)^2))^3)
    (hu : (d : ℝ)^4 * δ ≤ 1/1000)
    (hdeg : ∀ i ∈ Q, pointDensity Q k F i ≤ δ) (hb : mass (Q.powersetCard k) F ≤ δ) :
    (d : ℝ)^4 * av (Q.powersetCard k) (fun E => mass ((Q \ E).powersetCard k) F ^ 2) ≤
      6/5 * mass (Q.powersetCard k) F := by
  have hl := Nat.le_mul_of_pos_left k hd
  have hq : 2*k ≤ #Q := by omega
  let S := Q.powersetCard k
  let β := mass S F
  let L := linearPart Q k F
  let R := linearResidual Q k F
  let T := kernel Q k d
  have hβ : 0 ≤ β := mass_nonneg _ _
  have h₀ : ((d : ℝ)^2 * β)^2 ≤ β / 1000 := by
    have hβ' : (d : ℝ)^4 * β ≤ 1/1000 :=
      (mul_le_mul_of_nonneg_left hb (by positivity)).trans hu
    linarith only [mul_le_mul_of_nonneg_right hβ' hβ]
  have h₁ : (d : ℝ)^2 * sqMean S (T L) ≤ β / 1000 := by
    have hcon : sqMean S (T L) ≤ sqMean S L :=
      disjoint_contraction (by omega) (by omega) (by omega) hsize hsize
        (linear_swap hk hq (fun i hi => (hdeg i hi).trans hδ) (hb.trans hδ))
        (linearPart_mean hk hq F)
    exact (mul_le_mul_of_nonneg_left hcon (sq_nonneg _)).trans
      (small_linear_energy hk hq hd he hdeg hb)
  have h₂ : (d : ℝ)^2 * sqMean S (T R) ≤ β := residual_contraction hk hd hsize F
  let c := (d : ℝ)^2 * β
  let g := fun E => 25 * c^2 + 25 * ((d : ℝ)^2 * T L E ^ 2) +
    (11/10) * ((d : ℝ)^2 * T R E ^ 2)
  have hav : av S g ≤ 6/5 * β := by
    have hn : S.Nonempty := slice_nonempty (by omega)
    unfold g c
    rw [av_add, av_add, av_const hn, av_smul, av_smul, av_smul, av_smul]
    unfold sqMean at h₁ h₂
    linarith only [h₀, h₁, h₂, hβ]
  refine le_trans ?_ hav
  rw [← av_smul]
  apply av_mono
  intro E hE
  have hn := slice_nonempty (show k ≤ #(Q \ E) by rw [complement_size hE]; omega)
  have hsum : c + d * T L E + d * T R E = (d : ℝ)^2 * mass ((Q \ E).powersetCard k) F := by
    unfold R T linearResidual kernel centered c β S L
    rw [av_sub, av_sub, av_indicator, av_const hn]
    ring
  have h := three_squares c (d * T L E) (d * T R E)
  rw [hsum] at h
  unfold g
  linarith only [h]

/-- Uniform uncentred second moment for all sufficiently sparse families.
The threshold depends only on the two bounds on the sampling ratio. -/
theorem sparse_kernel_second (d C : ℕ) (hd : 1 ≤ d) (hC : 1 ≤ C) :
    ∃ η : ℝ, 0 < η ∧ ∀ (Q : Edge) (k : ℕ), 2 ≤ k → d*k ≤ #Q - k → #Q ≤ C*k →
      ∀ F : Family, mass (Q.powersetCard k) F ≤ η →
        (d : ℝ)^4 * av (Q.powersetCard k) (fun E => mass ((Q \ E).powersetCard k) F ^ 2) ≤
          6/5 * mass (Q.powersetCard k) F := by
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcp : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  let δ := min (1/4 : ℝ) (min ((1 / (1000 * (d : ℝ)^2))^3 / 576) (1 / (1000 * (d : ℝ)^4)))
  have hδ : 0 < δ := by unfold δ; positivity
  have hh : δ ≤ 1/4 := min_le_left _ _
  have he : 288 * (δ + δ^2) ≤ (1 / (1000 * (d : ℝ)^2))^3 := by
    have hu : δ ≤ (1 / (1000 * (d : ℝ)^2))^3 / 576 :=
      (min_le_right _ _).trans (min_le_left _ _)
    nlinarith
  have hu : (d : ℝ)^4 * δ ≤ 1/1000 := by
    have hu : δ ≤ 1 / (1000 * (d : ℝ)^4) := (min_le_right _ _).trans (min_le_right _ _)
    linarith only [(le_div_iff₀ (by positivity)).mp hu]
  refine ⟨δ / C, by positivity, ?_⟩
  intro Q k hk hsize hbound F hF
  have hmass : (C : ℝ) * mass (Q.powersetCard k) F ≤ δ := by
    rw [mul_comm]
    exact (le_div_iff₀ hcp).mp hF
  have hq : k ≤ #Q := by have := Nat.le_mul_of_pos_left k hd; omega
  exact small_kernel_second hk hd hsize hh he hu
    (fun _ hi => (pointDensity_le_mul (by omega) hq hbound F hi).trans hmass)
    ((le_mul_of_one_le_left (mass_nonneg _ _) (by exact_mod_cast hC : (1:ℝ) ≤ C)).trans hmass)

end
end FixT
