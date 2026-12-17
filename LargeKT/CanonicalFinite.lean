module

public import LargeKT.CanonicalCompact

/-! The canonical atomic measure carried by a finite price profile. -/

@[expose] public section

open Filter Topology Finset MeasureTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def atom (y : Coord) : EnergyMeasure := ⟨Measure.dirac y, inferInstance⟩

def finiteEnergy (N t : ℕ) (w : ℕ → ℝ) (σ : ℝ) : EnergyMeasure :=
  (σ^2).toNNReal • atom (coord 0) +
    ∑ i ∈ range N, (jumpEnergy (w i) / t).toNNReal • atom (coord (w i))

theorem finite_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {f : Coord → G} (hf : Continuous f) (N t : ℕ) (w : ℕ → ℝ) (σ : ℝ) :
    ∫ y, f y ∂(finiteEnergy N t w σ : Measure Coord) =
      (σ^2) • f (coord 0) + ∑ i ∈ range N, (jumpEnergy (w i) / t) • f (coord (w i)) := by
  have hi (η : EnergyMeasure) : Integrable f (η : Measure Coord) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (y : Coord) (a : ℝ) (ha : 0 ≤ a) :
      (∫ x, f x ∂((a.toNNReal • atom y : EnergyMeasure) : Measure Coord)) = a • f y := by
    rw [FiniteMeasure.toMeasure_smul, integral_smul_nnreal_measure, NNReal.smul_def,
      Real.coe_toNNReal _ ha, atom, FiniteMeasure.toMeasure_mk, integral_dirac]
  rw [finiteEnergy, FiniteMeasure.toMeasure_add, integral_add_measure (hi _) (hi _),
    heq _ _ (sq_nonneg _), FiniteMeasure.toMeasure_sum, integral_finsetSum_measure (fun _ _ => hi _)]
  congr 1
  exact sum_congr rfl fun i _ => heq _ _ (div_nonneg (jumpEnergy_nonneg _) (Nat.cast_nonneg _))

theorem energy_finite (N t : ℕ) (w : ℕ → ℝ) (σ : ℝ) :
    energy (finiteEnergy N t w σ) = canonicalEnergy N t w σ := by
  have h := finite_integral (continuous_const (y := (1:ℝ))) N t w σ
  rw [energy_real, canonicalEnergy]
  simpa only [integral_const, smul_eq_mul, mul_one, Finset.sum_div] using h

theorem unitLoss_finite (N t : ℕ) (w : ℕ → ℝ) (σ : ℝ) :
    unitLoss (finiteEnergy N t w σ) = σ^2 + unitGap N t w := by
  rw [unitLoss, finite_integral gapTest_continuous, gapTest_coord, unitGap, Finset.sum_div]
  have hz : unitTest 0 = 1 := by norm_num [unitTest]
  simp only [gapTest_coord, smul_eq_mul, hz, mul_one, unitCost, div_mul_eq_mul_div]

theorem characteristic_finite (N t : ℕ) (w : ℕ → ℝ) (σ r u : ℝ) :
    characteristic (finiteEnergy N t w σ) r u = poissonCharacteristic N t w σ r u := by
  rw [characteristic, finite_integral (kernel_continuous u), poissonCharacteristic,
    kernel_gaussian, Barrier.intensity]
  simp only [Complex.real_smul, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_natCast,
    div_mul_eq_mul_div, kernel_finite, Finset.sum_div, raw]
  congr 2
  ring

private theorem coord_order {x r : ℝ} (h : -r ≤ x) :
    -r * (1 - |(coord x).val|) ≤ (coord x).val := by
  rw [coord_gap]
  change -r * (1 / (1 + |x|)) ≤ x / (1 + |x|)
  rw [← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right h (by positivity)

theorem supported_finite {N t : ℕ} {w : ℕ → ℝ} {σ r : ℝ}
    (hn : NormalizedEnergy N t w σ r) : Supported (finiteEnergy N t w σ) r := by
  have ha (x : ℝ) (h : -r ≤ x) (a : ℝ≥0) : Supported (a • atom (coord x)) r := by
    rw [Supported, FiniteMeasure.toMeasure_smul, atom, FiniteMeasure.toMeasure_mk]
    apply Measure.ae_smul_measure
    simpa using coord_order h
  rw [Supported, finiteEnergy, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_sum,
    ae_add_measure_iff, ae_finsetSum_measure_iff]
  exact ⟨ha 0 (neg_nonpos.mpr hn.external_nonneg) _, fun i hi =>
    ha (w i) (hn.jump_lower i (mem_range.mp hi)) _⟩

end

end LargeKT.Canonical

