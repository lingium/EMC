module

public import Common.Variance

/-!
# Linear projection on a finite slice

Double counting incidences on equicardinal subsets gives the linear projection and
the orthogonal residual. All inner products are uniform finite averages.
-/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

def pointSlice (Q : Edge) (k i : ℕ) : Family := (Q.powersetCard k).filter fun E => i ∈ E

def pointDensity (Q : Edge) (k : ℕ) (F : Family) (i : ℕ) := mass (pointSlice Q k i) F

def linearCoeff (Q : Edge) (k : ℕ) (F : Family) (i : ℕ) :=
  ((#Q : ℝ) - 1) / ((#Q : ℝ) - k) * (pointDensity Q k F i - mass (Q.powersetCard k) F)

def linearPart (Q : Edge) (k : ℕ) (F : Family) (E : Edge) :=
  ∑ i ∈ E, linearCoeff Q k F i

def linearResidual (Q : Edge) (k : ℕ) (F : Family) (E : Edge) :=
  centered (Q.powersetCard k) F E - linearPart Q k F E

variable {Q : Edge} {k i j : ℕ}

theorem pointSlice_card (hk : 1 ≤ k) (hi : i ∈ Q) :
    #(pointSlice Q k i) = (#Q - 1).choose (k - 1) := by
  simpa [pointSlice] using card_filter_powersetCard_subset {i} Q k (by simpa) (by simpa)

private theorem pointSlice_pair_card (hk : 2 ≤ k) (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) :
    #((pointSlice Q k i).filter fun E => j ∈ E) = (#Q - 2).choose (k - 2) := by
  have heq : ((pointSlice Q k i).filter fun E => j ∈ E) =
      ((Q.powersetCard k).filter fun E => ({i, j} : Edge) ⊆ E) := by
    ext E
    simp [pointSlice, and_assoc, insert_subset_iff]
  rw [heq, card_filter_powersetCard_subset _ _ _ (by exact insert_subset hi (singleton_subset_iff.mpr hj)) (by simp [hij, hk])]
  simp [hij]

private theorem point_card_ratio {m : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    ((m - 1).choose (k - 1) : ℝ) = k / (m : ℝ) * m.choose k := by
  have heq := Nat.add_one_mul_choose_eq (m - 1) (k - 1)
  rw [Nat.sub_add_cancel hm, Nat.sub_add_cancel hk] at heq
  rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_pos.mpr hm).ne', mul_comm, mul_comm (k : ℝ)]
  exact_mod_cast heq

theorem pointSlice_ratio (hk : 1 ≤ k) (hi : i ∈ Q) :
    (#(pointSlice Q k i) : ℝ) = k / (#Q : ℝ) * #(Q.powersetCard k) := by
  rw [pointSlice_card hk hi, card_powersetCard]
  exact point_card_ratio (card_pos.mpr ⟨i, hi⟩) hk

private theorem pointSlice_pair_ratio (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q)
    (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) :
    (#((pointSlice Q k i).filter fun E => j ∈ E) : ℝ) =
      ((k : ℝ) - 1) / ((#Q : ℝ) - 1) * #(pointSlice Q k i) := by
  rw [pointSlice_pair_card hk hi hj hij, pointSlice_card (by omega) hi]
  have h := point_card_ratio (m := #Q - 1) (k := k - 1) (by omega) (by omega)
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_sub (show 1 ≤ #Q by omega), Nat.cast_one] at h
  exact h

/-- Two orders of summation, over vertices and over edges. -/
theorem linear_sum_incidence {A : Family} (hA : ∀ E ∈ A, E ⊆ Q) (h : ℕ → ℝ) (f : Edge → ℝ) :
    ∑ E ∈ A, (∑ i ∈ E, h i) * f E = ∑ i ∈ Q, h i * ∑ E ∈ A with i ∈ E, f E := by
  simp only [sum_filter, mul_sum, mul_ite, mul_zero]
  rw [sum_comm (s := Q)]
  refine sum_congr rfl ?_
  intro E hE
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hA E hE), sum_mul]

theorem linear_slice_incidence (Q : Edge) (k : ℕ) (h : ℕ → ℝ) (f : Edge → ℝ) :
    ∑ E ∈ Q.powersetCard k, (∑ i ∈ E, h i) * f E =
      ∑ i ∈ Q, h i * ∑ E ∈ pointSlice Q k i, f E :=
  linear_sum_incidence (fun _ he => (mem_powersetCard.mp he).1) h f

theorem linear_point_sum (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (hi : i ∈ Q) (h : ℕ → ℝ) :
    ∑ E ∈ pointSlice Q k i, ∑ j ∈ E, h j =
      (#(pointSlice Q k i) : ℝ) *
        (h i + ((k : ℝ) - 1) / ((#Q : ℝ) - 1) * ((∑ j ∈ Q, h j) - h i)) := by
  have hsub : ∀ E ∈ pointSlice Q k i, E ⊆ Q :=
    fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).1
  have hsum := linear_sum_incidence hsub h (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at hsum
  rw [hsum, ← sum_erase_add Q _ hi]
  have hself : (pointSlice Q k i).filter (fun E => i ∈ E) = pointSlice Q k i :=
    filter_true_of_mem fun E he => (mem_filter.mp he).2
  rw [hself]
  have hdiff : ∑ j ∈ Q.erase i, h j * (#((pointSlice Q k i).filter fun E => j ∈ E) : ℝ) =
      ∑ j ∈ Q.erase i, h j *
        (((k : ℝ) - 1) / ((#Q : ℝ) - 1) * #(pointSlice Q k i)) := by
    refine sum_congr rfl ?_
    intro j hj
    rw [pointSlice_pair_ratio hk hQ hi (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm]
  rw [hdiff, ← sum_mul, sum_erase_eq_sub hi]
  ring


theorem linear_form_mean (hk : 1 ≤ k) (hQ : k ≤ #Q) (h : ℕ → ℝ) :
    av (Q.powersetCard k) (fun E => ∑ i ∈ E, h i) = k / (#Q : ℝ) * ∑ i ∈ Q, h i := by
  have hden : (0 : ℝ) < #(Q.powersetCard k) := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty hQ))
  have hsum := linear_slice_incidence Q k h (fun _ => 1)
  simp only [mul_one, sum_const, nsmul_eq_mul] at hsum
  rw [av, hsum, div_eq_iff hden.ne', mul_comm ((k : ℝ) / #Q), mul_assoc, sum_mul]
  exact sum_congr rfl fun i hi => by rw [pointSlice_ratio hk hi]

/-- The exact second moment of a linear statistic. -/
theorem linear_form_second (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (h : ℕ → ℝ) :
    let p := (k : ℝ) / #Q
    let q := ((k : ℝ) - 1) / ((#Q : ℝ) - 1)
    sqMean (Q.powersetCard k) (fun E => ∑ i ∈ E, h i) =
      p * (1 - q) * (∑ i ∈ Q, h i ^ 2) + p * q * (∑ i ∈ Q, h i) ^ 2 := by
  intro p q
  let S := Q.powersetCard k
  have hp : (0 : ℝ) < #S := Nat.cast_pos.mpr (card_pos.mpr (slice_nonempty (by omega)))
  let H := ∑ i ∈ Q, h i
  have hi (i : ℕ) (hi : i ∈ Q) :
      h i * (∑ E ∈ pointSlice Q k i, ∑ j ∈ E, h j) =
        p * (1 - q) * h i ^ 2 * #S + p * q * H * h i * #S := by
    rw [linear_point_sum hk hQ hi, pointSlice_ratio (by omega) hi]
    unfold p q H S
    ring
  change (∑ E ∈ S, (∑ i ∈ E, h i) ^ 2) / (#S : ℝ) = _
  rw [div_eq_iff hp.ne']
  have hz := linear_slice_incidence Q k h (fun E => ∑ i ∈ E, h i)
  simp only [← sq] at hz
  rw [hz, sum_congr rfl hi, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum]
  unfold H
  ring

private theorem weighted_point_sums (Q : Edge) (k : ℕ) (f : Edge → ℝ) :
    (∑ i ∈ Q, ∑ E ∈ pointSlice Q k i, f E) = k * (∑ E ∈ Q.powersetCard k, f E) := by
  have h := linear_slice_incidence Q k (fun _ => 1) f
  simp only [sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  rw [← h, mul_sum]
  exact sum_congr rfl fun E he => by rw [(mem_powersetCard.mp he).2]

private theorem centered_point_identity (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family)
    (hi : i ∈ Q) :
    (∑ E ∈ pointSlice Q k i, centered (Q.powersetCard k) F E) =
      (pointDensity Q k F i - mass (Q.powersetCard k) F) * #(pointSlice Q k i) := by
  have hn : (pointSlice Q k i).Nonempty := card_pos.mp (by
    rw [pointSlice_card (by omega) hi]
    exact Nat.choose_pos (by omega))
  have hp : (0 : ℝ) < #(pointSlice Q k i) := Nat.cast_pos.mpr (card_pos.mpr hn)
  have heq : av (pointSlice Q k i) (centered (Q.powersetCard k) F) =
      pointDensity Q k F i - mass (Q.powersetCard k) F := by
    unfold centered
    rw [av_sub, av_indicator, av_const hn]
    rfl
  exact (div_eq_iff hp.ne').mp heq

theorem sum_linearCoeff (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    ∑ i ∈ Q, linearCoeff Q k F i = 0 := by
  let S := Q.powersetCard k
  have hs : S.Nonempty := slice_nonempty (by omega)
  have hp : (0 : ℝ) < #S := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hcent := (div_eq_iff hp.ne').mp (centered_mean hs F)
  have hz : ∑ i ∈ Q, ∑ E ∈ pointSlice Q k i, centered S F E = 0 := by
    rw [weighted_point_sums, hcent, zero_mul, mul_zero]
  let D := ((#Q - 1).choose (k - 1) : ℝ)
  have hD : 0 < D := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hθ : ∑ i ∈ Q, (pointDensity Q k F i - mass S F) = 0 := by
    apply (mul_eq_zero.mp (show (∑ i ∈ Q, (pointDensity Q k F i - mass S F)) * D = 0 from ?_)).resolve_right hD.ne'
    rw [sum_mul, ← hz]
    exact sum_congr rfl fun i hi => by
      rw [centered_point_identity hk hQ F hi, pointSlice_card (by omega) hi]
  unfold linearCoeff
  rw [← mul_sum, hθ, mul_zero]

theorem linearPart_mean (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    av (Q.powersetCard k) (linearPart Q k F) = 0 := by
  unfold linearPart
  rw [linear_form_mean (by omega) (by omega), sum_linearCoeff hk hQ, mul_zero]

theorem linearResidual_mean (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    av (Q.powersetCard k) (linearResidual Q k F) = 0 := by
  unfold linearResidual
  rw [av_sub, centered_mean (slice_nonempty (by omega)), linearPart_mean hk hQ, sub_zero]

theorem linearResidual_point_sum (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family)
    {i : ℕ} (hi : i ∈ Q) :
    ∑ E ∈ pointSlice Q k i, linearResidual Q k F E = 0 := by
  have hp : (k : ℝ) < #Q := by exact_mod_cast (show k < #Q by omega)
  have hm : (1 : ℝ) < #Q := by exact_mod_cast (show 1 < #Q by omega)
  have h1 := sub_pos.mpr hp
  have h2 := sub_pos.mpr hm
  unfold linearResidual linearPart
  rw [sum_sub_distrib, centered_point_identity hk hQ F hi,
    linear_point_sum hk hQ hi, sum_linearCoeff hk hQ]
  unfold linearCoeff
  field_simp
  ring


theorem linear_orthogonal (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    av (Q.powersetCard k) (fun E => linearPart Q k F E * linearResidual Q k F E) = 0 := by
  unfold av linearPart
  rw [linear_slice_incidence, sum_eq_zero, zero_div]
  intro i hi
  rw [linearResidual_point_sum hk hQ F hi, mul_zero]

/-- The linear energy equals the average of the linear statistic truncated to the family. -/
theorem linearPart_energy_identity (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    sqMean (Q.powersetCard k) (linearPart Q k F) =
      av (Q.powersetCard k) (fun E => if E ∈ F then linearPart Q k F E else 0) := by
  let S := Q.powersetCard k
  let L := linearPart Q k F
  have h : av S (fun E => if E ∈ F then L E else 0) =
      av S (fun E => L E * linearResidual Q k F E + L E ^ 2 + mass S F * L E) := by
    apply av_congr
    intro E _
    dsimp only [linearResidual, centered, S, L]
    split <;> ring
  rw [av_add, av_add, av_smul, linear_orthogonal hk hQ, linearPart_mean hk hQ] at h
  simpa [S, L, sqMean] using h.symm

theorem linear_energy_split (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    let S := Q.powersetCard k
    sqMean S (linearPart Q k F) + sqMean S (linearResidual Q k F) =
      mass S F * (1 - mass S F) := by
  intro S
  let L := linearPart Q k F
  let R := linearResidual Q k F
  have h : sqMean S (centered S F) = av S (fun E => L E ^ 2 + R E ^ 2 + 2 * (L E * R E)) := by
    apply av_congr
    intro E _
    dsimp only [R, L, S, linearResidual]
    ring
  rw [indicator_variance (slice_nonempty (by omega)), av_add, av_add, av_smul,
    linear_orthogonal hk hQ, mul_zero, add_zero] at h
  exact h.symm

theorem sqMean_nonneg_slice (A : Family) (f : Edge → ℝ) : 0 ≤ sqMean A f :=
  div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _)

theorem linearResidual_sqMean (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    sqMean (Q.powersetCard k) (linearResidual Q k F) ≤ mass (Q.powersetCard k) F := by
  have h := linear_energy_split hk hQ F
  dsimp only at h
  nlinarith [sqMean_nonneg_slice (Q.powersetCard k) (linearPart Q k F),
    sq_nonneg (mass (Q.powersetCard k) F)]

theorem linearPart_sqMean (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family) :
    sqMean (Q.powersetCard k) (linearPart Q k F) ≤ mass (Q.powersetCard k) F := by
  have h := linear_energy_split hk hQ F
  dsimp only at h
  nlinarith [sqMean_nonneg_slice (Q.powersetCard k) (linearResidual Q k F),
    sq_nonneg (mass (Q.powersetCard k) F)]

theorem linearCoeff_bound (hk : 2 ≤ k) (hQ : 2 * k ≤ #Q) (F : Family)
    {δ : ℝ} (hδ : ∀ i ∈ Q, pointDensity Q k F i ≤ δ) (hβ : mass (Q.powersetCard k) F ≤ δ)
    {i : ℕ} (hi : i ∈ Q) : |linearCoeff Q k F i| ≤ 2 * δ := by
  have h0 : 0 ≤ mass (Q.powersetCard k) F := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have h1 : 0 ≤ pointDensity Q k F i := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hm : (2 : ℝ) * k ≤ #Q := by exact_mod_cast hQ
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < (#Q : ℝ) - k := by linarith
  have hbound : ((#Q : ℝ) - 1) / ((#Q : ℝ) - k) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  unfold linearCoeff
  rw [abs_mul, abs_of_nonneg (div_nonneg (by linarith : (0 : ℝ) ≤ #Q - (1 : ℝ)) hp.le)]
  exact mul_le_mul hbound (abs_le.mpr ⟨by linarith, by linarith [hδ i hi]⟩) (abs_nonneg _) (by norm_num)

end

end LargeKT

