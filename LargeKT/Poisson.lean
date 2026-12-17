module

public import LargeKT.Mixture
public import LargeKT.ScalarCharacteristic

/-! The comparison with independent compensated Poisson jumps. -/

@[expose] public section

open Finset Filter Topology MeasureTheory

namespace LargeKT

noncomputable section

variable {n k t N : ℕ}

def labels (n N : ℕ) (w : ℕ → ℝ) := activeLabels N w ∪ (range n \ range N)

theorem labels_disjoint (w : ℕ → ℝ) (n N : ℕ) :
    Disjoint (activeLabels N w) (range n \ range N) :=
  disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (mem_filter.mp h).1

theorem labels_subset (hN : N ≤ n) (w : ℕ → ℝ) : labels n N w ⊆ range n :=
  union_subset ((filter_subset ..).trans (range_mono hN)) (sdiff_subset ..)

theorem labels_card (hN : N ≤ n) (w : ℕ → ℝ) : #(labels n N w) = #(activeLabels N w) + (n-N) := by
  rw [labels, card_union_of_disjoint (labels_disjoint ..), card_sdiff_of_subset (range_mono hN),
    card_range, card_range]

def markValue (N : ℕ) (w : ℕ → ℝ) (r u : ℝ) (i : ℕ) :=
  ((if i < N then w i else -r : ℝ) : ℂ) * u * Complex.I

def marks (N : ℕ) (w : ℕ → ℝ) (r u : ℝ) (i : ℕ) := Complex.exp (markValue N w r u i)

theorem norm_marks (N : ℕ) (w : ℕ → ℝ) (r u : ℝ) (i : ℕ) : ‖marks N w r u i‖ ≤ 1 := by
  unfold marks markValue
  rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

def translateExponent (N t : ℕ) (w : ℕ → ℝ) (h u : ℝ) : ℂ :=
  ((h : ℂ) - (∑ i ∈ range N, (w i : ℂ)) / t) * u * Complex.I

theorem norm_translate (N t : ℕ) (w : ℕ → ℝ) (h u : ℝ) :
    ‖Complex.exp (translateExponent N t w h u)‖ = 1 := by
  have he : translateExponent N t w h u =
      (((h - (∑ i ∈ range N, w i) / t) * u : ℝ) : ℂ) * Complex.I := by
    unfold translateExponent
    push_cast
    rfl
  rw [he, Complex.norm_exp_ofReal_mul_I]

private theorem marked_exponent {E : Edge} (he : E ⊆ range n)
    (N t : ℕ) (w : ℕ → ℝ) (r h u : ℝ) :
    ((rowScore N t w r E + h : ℝ) : ℂ) * u * Complex.I =
      translateExponent N t w h u +
      ∑ i ∈ labels n N w, if i ∈ E then markValue N w r u i else 0 := by
  have h₁ : ∑ i ∈ activeLabels N w, (if i ∈ E then markValue N w r u i else 0) =
      ((∑ i ∈ range N, w i * (if i ∈ E then 1 else 0) : ℝ) : ℂ) * u * Complex.I := by
    push_cast
    rw [sum_mul, sum_mul]
    have hh : activeLabels N w ⊆ range N := filter_subset ..
    refine (sum_congr rfl ?_).trans (sum_subset hh ?_)
    · intro i hi
      simp only [markValue, ite_eq_left (mem_range.mp (mem_filter.mp hi).1)]
      split <;> simp
    · intro i hi hnot
      have h0 : w i = 0 := Classical.byContradiction fun h => hnot (mem_filter.mpr ⟨hi, h⟩)
      simp [h0]
  have h₂ : ∑ i ∈ range n \ range N, (if i ∈ E then markValue N w r u i else 0) =
      (#(E \ range N) : ℂ) * (-(r : ℂ) * u * Complex.I) := by
    rw [← sum_filter, filter_mem_eq_inter]
    have hE : (range n \ range N) ∩ E = E \ range N := by
      ext x
      rw [mem_inter, Finset.mem_sdiff, Finset.mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨he h.1, h.2⟩, h.1⟩⟩
    rw [hE, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro i hi
    have hl := (mem_sdiff.mp hi).2
    rw [mem_range] at hl
    simp only [markValue, ite_eq_right hl, Complex.ofReal_neg]
  rw [labels, sum_union (labels_disjoint ..), h₁, h₂, translateExponent, rowScore]
  simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
  push_cast
  ring

theorem mixture_marked (hkn : k ≤ n) (N t : ℕ) (w : ℕ → ℝ) (σ r h u : ℝ) :
    charFun (mixture n k σ (fun E => rowScore N t w r E + h) : Measure ℝ) u =
      Complex.exp (-(σ : ℂ)^2 * (u : ℂ)^2 / 2) *
      (Complex.exp (translateExponent N t w h u) *
        sliceMean n k (markedProduct (marks N w r u) (labels n N w))) := by
  rw [mixture_fourier hkn]
  congr 1
  rw [sliceMean, sliceMean, ← mul_div_assoc, mul_sum]
  congr 1
  apply sum_congr rfl
  intro E he
  rw [marked_exponent (mem_slice.mp he).1, Complex.exp_add, Complex.exp_sum]
  congr 1
  apply prod_congr rfl
  intro i _
  split <;> simp [marks]

def finiteExponent (n N t : ℕ) (w : ℕ → ℝ) (r u : ℝ) :=
  ∑ i ∈ labels n N w, (marks N w r u i - 1) / t

def outerCorrection (n N t : ℕ) (r h u : ℝ) : ℂ :=
  -(h : ℂ) * u * Complex.I +
    (((-Real.log (1 - Real.exp (-1)) : ℝ) : ℂ) - (↑(n-N : ℕ) : ℂ) / t) *
      (Complex.exp (-(r : ℂ) * u * Complex.I) - 1)

theorem exponent_match (hN : N ≤ n) (t : ℕ) (w : ℕ → ℝ) (σ r h u : ℝ) :
    poissonCharacteristic N t w σ r u =
      Complex.exp (-(σ : ℂ)^2 * (u : ℂ)^2 / 2) *
      (Complex.exp (translateExponent N t w h u) *
        (Complex.exp (finiteExponent n N t w r u) *
          Complex.exp (outerCorrection n N t r h u))) := by
  let z := fun i => Complex.exp ((w i : ℂ) * u * Complex.I) - 1
  have h₁ : ∑ i ∈ activeLabels N w, (marks N w r u i - 1) / t =
      (∑ i ∈ range N, z i) / t := by
    simp_rw [div_eq_mul_inv, ← sum_mul]
    congr 1
    have hsub : activeLabels N w ⊆ range N := filter_subset ..
    refine (sum_congr rfl ?_).trans (sum_subset hsub ?_)
    · intro i hi
      simp only [z, marks, markValue, ite_eq_left (mem_range.mp (mem_filter.mp hi).1)]
    · intro i hi ho
      have hz : w i = 0 := Classical.byContradiction fun h => ho (mem_filter.mpr ⟨hi, h⟩)
      simp [z, hz]
  have h₂ : ∑ i ∈ range n \ range N, (marks N w r u i - 1) / t =
      (↑(n-N : ℕ) : ℂ) * ((Complex.exp (-(r : ℂ) * u * Complex.I) - 1) / t) := by
    rw [← show #(range n \ range N) = n - N by
      rw [card_sdiff_of_subset (range_mono hN), card_range, card_range],
      ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro i hi
    have hl := (mem_sdiff.mp hi).2
    rw [mem_range] at hl
    simp only [marks, markValue, ite_eq_right hl, Complex.ofReal_neg]
  rw [poissonCharacteristic, finiteExponent, labels, sum_union (labels_disjoint ..), h₁, h₂,
    translateExponent, outerCorrection, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  unfold z
  simp_rw [sum_sub_distrib, ← sum_mul]
  ring

theorem characteristic_error (hk : 1 ≤ k) (ht : 2 ≤ t) (hn : k*t ≤ n) (hu : n ≤ k*t+t)
    (hN : N ≤ n) (w : ℕ → ℝ) (σ r h u : ℝ) :
    ‖charFun (mixture n k σ (fun E => rowScore N t w r E + h) : Measure ℝ) u -
      poissonCharacteristic N t w σ r u‖ ≤
      (#(labels n N w) : ℝ) * markError n t #(labels n N w) +
        ‖Complex.exp (outerCorrection n N t r h u) - 1‖ := by
  let φ := sliceMean n k (markedProduct (marks N w r u) (labels n N w))
  let P := Complex.exp (finiteExponent n N t w r u)
  let C := Complex.exp (outerCorrection n N t r h u)
  have hp : ‖P‖ ≤ 1 := by
    unfold P finiteExponent
    rw [Complex.exp_sum]
    apply (Finset.norm_prod_le ..).trans
    exact prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun i _ => (small_complex_jump ht (norm_marks N w r u i)).1)
  have hg : ‖Complex.exp (-(σ : ℂ)^2 * (u : ℂ)^2 / 2)‖ ≤ 1 := by
    rw [show -(σ : ℂ)^2 * (u : ℂ)^2 / 2 = ((-(σ^2 * u^2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  rw [mixture_marked ((Nat.le_mul_of_pos_right _ (by omega : 0 < t)).trans hn),
    exponent_match hN t w σ r h, ← mul_sub, ← mul_sub, norm_mul, norm_mul,
    norm_translate, one_mul]
  apply (mul_le_of_le_one_left (norm_nonneg _) hg).trans
  change ‖φ - P * C‖ ≤ _
  rw [show φ - P*C = (φ-P) - P*(C-1) by ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  exact add_le_add (marked_poisson hk ht hn hu (labels_subset hN w) (norm_marks N w r u))
    (mul_le_of_le_one_left (norm_nonneg _) hp)

end

end LargeKT
