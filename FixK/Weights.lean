module

public import FixK.Cover
public import FixK.System
public import SharpTailMatching.Matching.ProbabilityStability
public import SharpTailMatching.Matching.EmpiricalSampling
public import SharpTailMatching.Matching.BinomialApproximation

/-! A fully covered color determines the common weight profile.
The sampling argument uses the empirical-law lemmas of Li and Liu. -/

@[expose] public section

open MeasureTheory Finset LargeKT SharpTailMatching SharpTailMatching.Matching
open scoped NNReal

namespace FixK

noncomputable section

variable {n k t : ℕ}

/-- An edge family on the prefix, viewed on a finite type for empirical sampling. -/
def onFin (n k : ℕ) (H : Family) : Finset (Finset (Fin n)) :=
  (univ.powersetCard k).filter fun E => E.image Fin.val ∈ H

theorem onFin_uniform (H : Family) : Matching.IsUniform k (onFin n k H) :=
  fun _ he => (mem_powersetCard.mp (mem_filter.mp he).1).2

theorem onFin_image {H : Family} (hu : H ⊆ slice n k) :
    (onFin n k H).image (image Fin.val) = H := by
  ext E
  constructor
  · rintro he
    obtain ⟨A, ha, rfl⟩ := mem_image.mp he
    exact (mem_filter.mp ha).2
  · intro he
    obtain ⟨hs, hk⟩ := mem_slice.mp (hu he)
    have hb : ∀ x ∈ E, x < n := fun x hx => mem_range.mp (hs hx)
    refine mem_image.mpr ⟨E.attachFin hb, mem_filter.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _, (card_attachFin ..).trans hk⟩, ?_⟩, image_val_attachFin hb⟩
    rwa [image_val_attachFin]

theorem onFin_card {H : Family} (hu : H ⊆ slice n k) : #(onFin n k H) = #H :=
  (card_image_of_injective _ (image_injective Fin.val_injective)).symm.trans
    (congrArg card (onFin_image hu))

theorem onFin_covered {H : Family} {w : ℕ → ℝ} (hw : ∀ E ∈ H, 1 ≤ ∑ v ∈ E, w v) :
    uncoveredFamily (onFin n k H) (fun v => w v.val) = ∅ := by
  apply eq_empty_of_forall_notMem
  intro E he
  obtain ⟨he, hl⟩ := mem_filter.mp he
  have h := hw _ (mem_filter.mp he).2
  rw [sum_image Fin.val_injective.injOn] at h
  exact hl.not_ge h

/-- All weights are prescribed, including the choice of vertices carrying them.
Only the top color has to be covered at threshold one. -/
theorem rigid_weights (hk : 2 ≤ k) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t n : ℕ, 2 ≤ t → k*t ≤ n →
      (k : ℝ)^2 ≤ δ*n → ∀ H : Family, H ⊆ slice n k → bound n k t ≤ #H →
      ∀ w : ℕ → ℝ, (∀ v, 0 ≤ w v) → (∀ v, w v ≤ 1) →
        (∑ v ∈ range n, w v) ≤ (↑(t-1 : ℕ) : ℝ) + δ*n →
        (∀ E ∈ H, 1 ≤ ∑ v ∈ E, w v) →
        |(∑ v ∈ range n, w v) - (↑(t-1 : ℕ) : ℝ)| ≤ η*n ∧
          ((∑ v ∈ range n, twoAtomCost 1 (w v)) ≤ η*n ∨
           (∑ v ∈ range n, twoAtomCost (k : ℝ)⁻¹ (w v)) ≤ η*n) := by
  obtain ⟨δ, hd, hlaw⟩ := law_stability k (by omega) hη
  refine ⟨δ, hd, ?_⟩
  intro t n ht hn herr H hu hsize w hw hw1 hsum hc
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hn' : 0 < n := (Nat.mul_pos (by omega : 0 < k) (by omega : 0 < t)).trans_le hn
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr hn'
  let : NeZero n := ⟨hn'.ne'⟩
  let s := t-1
  have hs : s+1 = t := by unfold s; omega
  let x : ℝ := s / (n : ℝ)
  have hx : x ≤ (k : ℝ)⁻¹ := by
    apply (div_le_iff₀ hp).mpr
    apply (mul_le_mul_iff_right₀ hk').mp
    rw [← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]
    exact_mod_cast (Nat.mul_le_mul_left k (show s ≤ t by omega)).trans hn
  let W : Fin n → SharpTailMatching.Probability.UnitInterval :=
    fun v => ⟨⟨w v, hw v⟩, zero_le, by exact_mod_cast hw1 v⟩
  let μ := empiricalUnitLaw W
  have hm : realUnitMean μ = (∑ v ∈ range n, w v) / n := by
    rw [realUnitMean_empiricalUnitLaw, Fintype.card_fin, ← Fin.sum_univ_eq_sum_range]
    rfl
  have hmean : realUnitMean μ ≤ x + δ := by
    rw [hm, div_le_iff₀ hp, add_mul, show x * n = s from div_mul_cancel₀ _ hp.ne']
    exact hsum
  have hsample := factorial_covered_card_le_unitTail (onFin_uniform (k := k) H) W
  change (k.factorial : ℝ) * ((#(onFin n k H) : ℝ) -
    #(uncoveredFamily (onFin n k H) (fun v => w v.val))) ≤
    (Probability.unitTail k μ).toReal * (Fintype.card (Fin n) : ℝ)^k at hsample
  rw [onFin_card hu, onFin_covered hc, card_empty, Nat.cast_zero, sub_zero,
    Fintype.card_fin] at hsample
  have hbin := candidate_density_le_binomial_max hk (show 1 ≤ s by omega)
    (show k*(s+1) ≤ n by rwa [hs])
  rw [coverSize, cliqueSize, hs, ← Nat.cast_max, max_comm (n.choose k - (n - s).choose k)] at hbin
  have htail : max (1-(1-x)^k) (((k : ℝ)*x)^k) - δ ≤ (Probability.unitTail k μ).toReal := by
    have hl : (k.factorial : ℝ) * bound n k t / (n : ℝ)^k ≤ (Probability.unitTail k μ).toReal :=
      (div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ)^k)).mpr
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hsize) (Nat.cast_nonneg _)).trans hsample)
    have hsmall := (div_le_iff₀ hp).mpr herr
    apply sub_le_iff_le_add.mpr
    exact hbin.trans (add_le_add hl hsmall)
  obtain ⟨hclose, hcost⟩ := hlaw x (div_nonneg (Nat.cast_nonneg _) hp.le) hx μ hmean htail
  have transfer (a : ℝ) (h : unitAtomCost a μ < η) :
      ∑ v ∈ range n, twoAtomCost a (w v) ≤ η * n := by
    rw [unitAtomCost_empiricalUnitLaw, Fintype.card_fin] at h
    rw [← Fin.sum_univ_eq_sum_range (fun v => twoAtomCost a (w v))]
    exact ((div_lt_iff₀ hp).mp h).le
  refine ⟨?_, hcost.imp (transfer _) (transfer _)⟩
  rw [hm, show x = _ from rfl, ← sub_div, abs_div, abs_of_pos hp] at hclose
  exact ((div_lt_iff₀ hp).mp hclose).le

end
end FixK
