module

public import LargeKT.LowDegree

/-!
# Disjoint sampling between slices of different ranks

The map from rank `k` to rank `r` uses a prescribed scaling factor. The reverse
map takes an ordinary average. Adjointness makes the alternating sequence of
second moments convex. When the transposition differences have mean zero, the same
argument applied to second differences yields another contraction factor.
-/

@[expose] public section

open Finset

namespace LargeKT

noncomputable section

variable {Q A : Edge} {k r i j d : ℕ} {f : Edge → ℝ}

/-- The inner product identity for one round trip between ranks. -/
private theorem roundtrip_pairing (Q : Edge) (k r : ℕ) (a : ℝ) (f g : Edge → ℝ) :
    a * pairing (Q.powersetCard r) (kernel Q k 1 f) (kernel Q k 1 g) =
      pairing (Q.powersetCard k) g (kernel Q r 1 (kernel Q k a f)) := by
  unfold pairing
  rw [← kernel_adjoint Q r k 1 g (kernel Q k a f), ← av_smul]
  refine av_congr ?_
  intro E _
  unfold kernel
  ring

private theorem pairing_self (S : Family) (f : Edge → ℝ) :
    pairing S f f = sqMean S f := by simp only [pairing, sqMean, sq]

/-- Convexity of the alternating second moments gives contraction on any class of functions
preserved by a round trip and having uniformly bounded second moments. -/
private theorem roundtrip_contraction {a M : ℝ} (ha : 0 ≤ a)
    (P : (Edge → ℝ) → Prop) (hf : P f)
    (hstep : ∀ g, P g → P (kernel Q r 1 (kernel Q k a g)))
    (hbound : ∀ g, P g → sqMean (Q.powersetCard k) g ≤ M) :
    a * sqMean (Q.powersetCard r) (kernel Q k 1 f) ≤ sqMean (Q.powersetCard k) f := by
  let S := Q.powersetCard k
  let R := Q.powersetCard r
  let D := kernel Q k 1
  let C := fun g => kernel Q r 1 (kernel Q k a g)
  let X := sqMean S
  let Y := fun g => a * sqMean R (D g)
  have h₁ (g : Edge → ℝ) : 2 * Y g ≤ X g + X (C g) := by
    have hx := two_pairing_le S g (C g)
    rw [show pairing S g (C g) = _ from (roundtrip_pairing Q k r a g g).symm, pairing_self] at hx
    exact hx
  have h₂ (g : Edge → ℝ) : 2 * X (C g) ≤ Y g + Y (C g) := by
    have hx := mul_le_mul_of_nonneg_left (two_pairing_le R (D g) (D (C g))) ha
    rw [mul_left_comm, show a * pairing R (D g) (D (C g)) = pairing S (C g) (C g) from
      roundtrip_pairing Q k r a g (C g), pairing_self, mul_add] at hx
    exact hx
  by_contra! hbad
  let δ := Y f - X f
  have hδ : 0 < δ := sub_pos.mpr hbad
  have hiter : ∀ n : ℕ, ∃ g, P g ∧ X f + n * δ ≤ X g ∧ X g + δ ≤ Y g := by
    intro n
    induction n with
    | zero => exact ⟨f, hf, by simp, by unfold δ; linarith⟩
    | succ n ih =>
      obtain ⟨g, hg, hX, hY⟩ := ih
      refine ⟨C g, hstep g hg, ?_, ?_⟩
      · rw [Nat.cast_succ]
        linarith [h₁ g]
      · linarith [h₁ g, h₂ g]
  obtain ⟨n, hn⟩ := exists_nat_gt ((M - X f) / δ)
  obtain ⟨g, hg, hX, _⟩ := hiter n
  have hM : X g ≤ M := hbound g hg
  linarith [(div_lt_iff₀ hδ).mp hn]

/-- A common scaling normalizes the first and second transposition differences of any
function on a finite slice. -/
private theorem bounded_rescaling (Q : Edge) {k : ℕ} (hk : 2 ≤ k) (f : Edge → ℝ) :
    ∃ c : ℝ, 0 < c ∧ SwapBound Q k (fun E => c * f E) ∧
      SecondBound Q k (fun E => c * f E) := by
  let M := ∑ E ∈ Q.powersetCard k, |f E|
  have hm : 0 ≤ M := sum_nonneg fun _ _ => abs_nonneg _
  let c := (1 + 4 * M)⁻¹
  have hc : 0 < c := by unfold c; positivity
  have hb (E : Edge) (he : E ∈ Q.powersetCard k) : |c * f E| ≤ 1 / 4 := by
    have hE : |f E| ≤ M := single_le_sum (f := fun E => |f E|) (fun _ _ => abs_nonneg _) he
    rw [abs_mul, abs_of_pos hc]
    unfold c
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  refine ⟨c, hc, ?_, ?_⟩
  · intro E he i hi j hj _
    linarith [(abs_le.mp (hb E he)).2, (abs_le.mp (hb _ (swap_inside he hi hj))).1]
  · intro i hi j hj hij A ha u hu v hv hvu
    have hgrad (B : Edge) (hB : B ∈ (reduced Q i j).powersetCard (k - 1)) :
        |grad i j (fun E => c * f E) B| ≤ 1 / 2 := by
      obtain ⟨hsub, hr⟩ := mem_powersetCard.mp hB
      have hq : B ⊆ Q := fun _ hx => (mem_erase.mp (mem_erase.mp (hsub hx)).2).2
      have hiB : i ∉ B := fun hx => notMem_erase _ _ (mem_erase.mp (hsub hx)).2
      have hjB : j ∉ B := fun hx => notMem_erase _ _ (hsub hx)
      have hi' := hb (insert i B) (mem_powersetCard.mpr ⟨insert_subset hi hq,
        by rw [card_insert_of_notMem hiB, hr]; omega⟩)
      have hj' := hb (insert j B) (mem_powersetCard.mpr ⟨insert_subset hj hq,
        by rw [card_insert_of_notMem hjB, hr]; omega⟩)
      exact (abs_sub _ _).trans (by linarith)
    linarith [(abs_le.mp (hgrad A ha)).2, (abs_le.mp (hgrad _ (swap_inside ha hu hv))).1]


private theorem contraction_rescale {c a : ℝ} (hc : 0 < c)
    (h : a * sqMean (Q.powersetCard r) (kernel Q k 1 (fun E => c * f E)) ≤
      sqMean (Q.powersetCard k) (fun E => c * f E)) :
    a * sqMean (Q.powersetCard r) (kernel Q k 1 f) ≤ sqMean (Q.powersetCard k) f := by
  have he : kernel Q k 1 (fun E => c * f E) = fun E => c * kernel Q k 1 f E := by
    funext E
    rw [kernel, kernel, av_smul, one_mul, one_mul]
  rw [he] at h
  simp only [sqMean, mul_pow, av_smul] at h
  rw [mul_left_comm] at h
  exact (mul_le_mul_iff_right₀ (sq_pos_of_pos hc)).mp h

/-- First differences give mean-square contraction across ranks without an additional norm
bound. -/
theorem asymmetric_contraction (hk : 2 ≤ k) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hds : d * k ≤ #Q - r) (hkr : k + r ≤ #Q)
    (h0 : av (Q.powersetCard k) f = 0) :
    (d : ℝ) * sqMean (Q.powersetCard r) (kernel Q k 1 f) ≤ sqMean (Q.powersetCard k) f := by
  obtain ⟨c, hc, hs, _⟩ := bounded_rescaling Q hk f
  let P := fun g => SwapBound Q k g ∧ av (Q.powersetCard k) g = 0
  apply contraction_rescale hc
  apply roundtrip_contraction (M := (k : ℝ) ^ 2) (Nat.cast_pos.mpr hd).le P
  · exact ⟨hs, by rw [av_smul, h0, mul_zero]⟩
  · rintro g ⟨hg, hm⟩
    have h1 : 1 * r ≤ #Q - k := by omega
    have h2 := (hg.kernel (by omega : 1 ≤ k) hds).kernel (by omega : 1 ≤ r) h1
    exact ⟨by simpa only [Nat.cast_one] using h2,
      by rw [kernel_mean hkr, kernel_mean (by omega : r + k ≤ #Q), hm, mul_zero, mul_zero]⟩
  · exact fun _ hg => hg.1.bounded hg.2 (by omega)

/-- Transposition derivative of the disjoint sampling operator between ranks. -/
theorem asymmetric_grad_kernel (hi : i ∈ Q) (hj : j ∈ Q) (hij : i ≠ j) (hk : 2 ≤ k)
    (hr : 2 ≤ r) (hkr : k + r ≤ #Q) (ha : A ∈ (reduced Q i j).powersetCard (r - 1))
    (d : ℕ) (f : Edge → ℝ) :
    grad i j (kernel Q k ((d : ℝ) ^ 2) f) A =
      -((d : ℝ) * k / ((#Q - r : ℕ) : ℝ)) *
        kernel (reduced Q i j) (k - 1) d (grad i j f) A := by
  let U := reduced Q i j \ A
  have hsa := (mem_powersetCard.mp ha).1
  have hia : i ∉ A := fun h => notMem_erase _ _ (mem_erase.mp (hsa h)).2
  have hja : j ∉ A := fun h => notMem_erase _ _ (hsa h)
  have hiu : i ∉ U := by simp [U, reduced]
  have hju : j ∉ U := by simp [U, reduced]
  have hu : #U + 1 = #Q - r := by
    unfold U
    rw [complement_size ha, reduced_card hi hj hij]
    omega
  have hl : Q \ insert i A = insert j U := by
    ext x
    simp only [U, reduced, mem_sdiff, mem_insert, mem_erase]
    grind
  have hright : Q \ insert j A = insert i U := by
    ext x
    simp only [U, reduced, mem_sdiff, mem_insert, mem_erase]
    grind
  unfold grad kernel
  rw [hl, hright, ← mul_sub, avg_insert_diff hiu hju (by omega : 1 ≤ k) (by omega),
    ← hu, Nat.cast_add, Nat.cast_one]
  unfold grad U at *
  ring

private theorem asymmetric_preserved (hk : 2 ≤ k) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hds : d * k ≤ #Q - r) (hkr : k + r ≤ #Q)
    (hz : ZeroGradient Q k f) (hs : SecondBound Q k f) :
    ZeroGradient Q r (kernel Q k ((d : ℝ) ^ 2) f) ∧
      SecondBound Q r (kernel Q k ((d : ℝ) ^ 2) f) := by
  have hred (i : ℕ) (hi : i ∈ Q) (j : ℕ) (hj : j ∈ Q) (hij : i ≠ j) :
      d * (k - 1) ≤ #(reduced Q i j) - (r - 1) := by
    rw [reduced_card hi hj hij, Nat.mul_sub, Nat.mul_one]
    omega
  have hp : (0 : ℝ) < ↑(#Q - r : ℕ) := Nat.cast_pos.mpr (by omega)
  have hle : (d : ℝ) * k / ((#Q - r : ℕ) : ℝ) ≤ 1 :=
    (div_le_one hp).mpr (by exact_mod_cast hds)
  constructor
  · intro i hi j hj hij
    have hsize : r - 1 + (k - 1) ≤ #(reduced Q i j) := by
      rw [reduced_card hi hj hij]
      omega
    rw [av_congr (fun E he => asymmetric_grad_kernel hi hj hij hk hr hkr he d f),
      av_smul, kernel_mean hsize, hz i hi j hj hij, mul_zero, mul_zero]
  · intro i hi j hj hij A ha u hu v hv hva
    have hsw := (hs i hi j hj hij).kernel (by omega : 1 ≤ k - 1) (hred i hi j hj hij)
    have hrev := hsw.reverse ha hu hv hva
    rw [asymmetric_grad_kernel hi hj hij hk hr hkr ha, asymmetric_grad_kernel hi hj hij hk hr hkr
      (swap_inside ha hu hv)]
    have hnon : 0 ≤ (d : ℝ) * k / ((#Q - r : ℕ) : ℝ) := by positivity
    linarith [mul_le_mul_of_nonneg_left hrev hnon]


/-- The operator gains an extra contraction factor when the function and all its
transposition derivatives have mean zero. -/
theorem asymmetric_high_order_contraction (hk : 2 ≤ k) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hds : d * k ≤ #Q - r) (hkr : k + r ≤ #Q)
    (hz : ZeroGradient Q k f) (h0 : av (Q.powersetCard k) f = 0) :
    (d : ℝ) ^ 2 * sqMean (Q.powersetCard r) (kernel Q k 1 f) ≤ sqMean (Q.powersetCard k) f := by
  by_cases h1 : d = 1
  · simpa [h1] using asymmetric_contraction hk hr hd hds hkr h0
  have hkk : 2 * k ≤ #Q :=
    (Nat.mul_le_mul_right k (by omega : 2 ≤ d)).trans (hds.trans (Nat.sub_le ..))
  obtain ⟨c, hc, _, hs⟩ := bounded_rescaling Q hk f
  let P := fun g => ZeroGradient Q k g ∧ SecondBound Q k g ∧ av (Q.powersetCard k) g = 0
  apply contraction_rescale hc
  apply roundtrip_contraction (M := (k : ℝ) ^ 2 * k ^ 2) (sq_nonneg _) P
  · refine ⟨?_, hs, by rw [av_smul, h0, mul_zero]⟩
    intro i hi j hj hij
    have he : grad i j (fun E => c * f E) = fun E => c * grad i j f E := by
      funext E
      simp only [grad, mul_sub]
    rw [he, av_smul, hz i hi j hj hij, mul_zero]
  · rintro g ⟨hz', hg, hm⟩
    obtain ⟨h₁, h₂⟩ := asymmetric_preserved hk hr hd hds hkr hz' hg
    have h3 := asymmetric_preserved hr hk (le_refl 1) (by omega) (by omega) h₁ h₂
    simp only [Nat.cast_one, one_pow] at h3
    exact ⟨h3.1, h3.2, by rw [kernel_mean hkr, kernel_mean (by omega : r + k ≤ #Q),
      hm, mul_zero, mul_zero]⟩
  · exact fun _ hg => high_order_bound hk hkk hg.1 hg.2.1 hg.2.2

private theorem asymmetric_density_formula (hkr : k + r ≤ #Q) (F : Family) :
    sqMean (Q.powersetCard r) (fun E => density (Q \ E) k F - density Q k F) =
      sqMean (Q.powersetCard r) (kernel Q k 1 (centered (Q.powersetCard k) F)) := by
  unfold sqMean
  refine av_congr ?_
  intro E he
  have hn := slice_nonempty (show k ≤ #(Q \ E) by rw [complement_size he]; omega)
  rw [kernel, one_mul]
  unfold centered
  rw [av_sub, av_indicator, av_const hn]
  rfl

theorem asymmetric_basic_variance (hk : 2 ≤ k) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hds : d * k ≤ #Q - r) (hkr : k + r ≤ #Q) (F : Family) :
    sqMean (Q.powersetCard r) (fun E => density (Q \ E) k F - density Q k F) ≤
      density Q k F / d := by
  have hn := slice_nonempty (show k ≤ #Q by omega)
  have hh := asymmetric_contraction hk hr hd hds hkr (centered_mean hn F)
  rw [indicator_variance hn] at hh
  rw [asymmetric_density_formula hkr, le_div_iff₀ (Nat.cast_pos.mpr hd), mul_comm, density]
  exact hh.trans (by nlinarith [sq_nonneg (mass (Q.powersetCard k) F)])

/-- Split a family indicator into its linear projection and an orthogonal residual. Apply
second-order contraction to the residual. -/
theorem asymmetric_variance (hk : 2 ≤ k) (hr : 2 ≤ r) (hd : 1 ≤ d)
    (hds : d * k ≤ #Q - r) (hkr : k + r ≤ #Q) (F : Family) :
    sqMean (Q.powersetCard r) (fun E => density (Q \ E) k F - density Q k F) ≤
      2 * (sqMean (Q.powersetCard k) (linearPart Q k F) / d + density Q k F / (d : ℝ) ^ 2) := by
  by_cases h1 : d = 1
  · refine le_trans (asymmetric_basic_variance hk hr hd hds hkr F) ?_
    simp only [h1, Nat.cast_one, one_pow, div_one, density]
    linarith [sqMean_nonneg_slice (Q.powersetCard k) (linearPart Q k F),
      mass_nonneg (Q.powersetCard k) F]
  have hkk : 2 * k ≤ #Q :=
    (Nat.mul_le_mul_right k (by omega : 2 ≤ d)).trans (hds.trans (Nat.sub_le ..))
  let S := Q.powersetCard k
  let T := Q.powersetCard r
  let L := linearPart Q k F
  let R := linearResidual Q k F
  let D := kernel Q k 1
  have hp : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hL : sqMean T (D L) ≤ sqMean S L / d := by
    rw [le_div_iff₀ hp, mul_comm]
    exact asymmetric_contraction hk hr hd hds hkr (linearPart_mean hk hkk F)
  have hR : sqMean T (D R) ≤ density Q k F / (d : ℝ) ^ 2 := by
    have hz : ZeroGradient Q k R := zeroGradient_of_point_sums (by omega)
      (fun _ hi => linearResidual_point_sum hk hkk F hi)
    rw [le_div_iff₀ (sq_pos_of_pos hp), mul_comm]
    exact (asymmetric_high_order_contraction hk hr hd hds hkr hz
      (linearResidual_mean hk hkk F)).trans (linearResidual_sqMean hk hkk F)
  rw [asymmetric_density_formula hkr]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hL hR) (by norm_num : (0 : ℝ) ≤ 2))
  rw [sqMean, sqMean, sqMean, ← av_add, ← av_smul]
  refine av_mono ?_
  intro E _
  have he : D (centered S F) E = D L E + D R E := by
    unfold D R L linearResidual kernel S
    rw [av_sub]
    ring
  change (D (centered S F) E)^2 ≤ 2 * ((D L E)^2 + (D R E)^2)
  rw [he]
  nlinarith [sq_nonneg (D L E - D R E)]

end

end LargeKT

