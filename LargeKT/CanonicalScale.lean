module

public import LargeKT.CanonicalFinite

/-! Scale changes of canonical measures, including the two compactification endpoints. -/

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

variable {d : ℝ}

private theorem positive_sum (hd : 0 < d) (y : Coord) :
    0 < d*(1-|y.val|) + |y.val| := by
  have h := abs_le.mpr y.property
  rcases h.eq_or_lt with he | hl
  · rw [he]; norm_num
  · exact add_pos_of_pos_of_nonneg (mul_pos hd (sub_pos.mpr hl)) (abs_nonneg _)

private theorem positive_max (hd : 0 < d) (y : Coord) :
    0 < max (d*(1-|y.val|)) |y.val| := by
  have h := positive_sum hd y
  exact lt_max_iff.mpr (by by_cases he : 0 < |y.val| <;> simp [he]; linarith)

/-- Implement `x ↦ x/d` in jump coordinates, fixing zero and both endpoints at infinity. -/
def scaleCoord (hd : 0 < d) (y : Coord) : Coord :=
  ⟨y.val / (d*(1-|y.val|) + |y.val|), by
    apply abs_le.mp
    rw [abs_div, abs_of_pos (positive_sum hd y), div_le_one (positive_sum hd y)]
    exact le_add_of_nonneg_left (mul_nonneg hd.le (sub_nonneg.mpr (abs_le.mpr y.property)))⟩

def scaleWeight (d : ℝ) (y : Coord) : ℝ :=
  max (1-|y.val|) |y.val| / (d * max (d*(1-|y.val|)) |y.val|)

theorem scaleCoord_continuous (hd : 0 < d) : Continuous (scaleCoord hd) := by
  exact (continuous_subtype_val.div (by fun_prop) (fun y => (positive_sum hd y).ne')).subtype_mk _

theorem scaleWeight_continuous (hd : 0 < d) : Continuous (scaleWeight d) := by
  unfold scaleWeight
  exact Continuous.div (by fun_prop) (by fun_prop) (fun y => (mul_pos hd (positive_max hd y)).ne')

theorem scaleWeight_pos (hd : 0 < d) (y : Coord) : 0 < scaleWeight d y := by
  have hh := positive_max one_pos y
  rw [one_mul] at hh
  exact div_pos hh (mul_pos hd (positive_max hd y))

private theorem jumpEnergy_div (x : ℝ) : jumpEnergy x = x^2 / max 1 |x| := by
  unfold jumpEnergy
  rcases le_total |x| 1 with h | h
  · rw [max_eq_left h, div_one, min_eq_left]
    nlinarith [sq_abs x, abs_nonneg x]
  · have hp : 0 < |x| := zero_lt_one.trans_le h
    rw [max_eq_right h, min_eq_right (by nlinarith [sq_abs x]), eq_div_iff hp.ne']
    nlinarith [sq_abs x]

theorem scaleCoord_finite (hd : 0 < d) (x : ℝ) : scaleCoord hd (coord x) = coord (x/d) := by
  apply Subtype.ext
  dsimp only [scaleCoord]
  rw [coord_gap, coord_abs]
  change x / (1+|x|) / (d * (1/(1+|x|)) + |x|/(1+|x|)) = x/d / (1 + |x/d|)
  rw [abs_div, abs_of_pos hd]
  field_simp

private theorem scaleWeight_finite (_hd : 0 < d) (x : ℝ) :
    scaleWeight d (coord x) = max 1 |x| / (d * max d |x|) := by
  have hp : 0 < 1 + |x| := by positivity
  rw [scaleWeight, coord_gap, coord_abs, ← mul_div_assoc, mul_one,
    max_div_div_right hp.le, max_div_div_right hp.le, ← mul_div_assoc,
    div_div_div_cancel_right₀ hp.ne']

theorem scale_energy_finite (hd : 0 < d) (x : ℝ) :
    jumpEnergy x * scaleWeight d (coord x) = jumpEnergy (x/d) := by
  rw [jumpEnergy_div, jumpEnergy_div, scaleWeight_finite hd, abs_div, abs_of_pos hd]
  have hh : max 1 (|x| / d) = max d |x| / d := by
    simpa only [div_self hd.ne'] using max_div_div_right hd.le d |x|
  rw [hh, div_pow]
  have h1 : 0 < max 1 |x| := lt_max_of_lt_left zero_lt_one
  have h2 : 0 < max d |x| := lt_max_of_lt_left hd
  field_simp

private theorem inverse_coord {y : Coord} (hy : |y.val| < 1) :
    coord (y.val / (1-|y.val|)) = y := by
  have hp := sub_pos.mpr hy
  apply Subtype.ext
  change y.val / (1-|y.val|) / (1 + |y.val / (1-|y.val|)|) = y.val
  rw [abs_div, abs_of_pos hp]
  have h : 1 + |y.val| / (1-|y.val|) = 1/(1-|y.val|) := by field_simp; ring
  rw [h, div_div_div_cancel_right₀ hp.ne', div_one]

theorem scale_kernel (hd : 0 < d) (u : ℝ) (y : Coord) :
    (scaleWeight d y : ℂ) * exponentKernel u (scaleCoord hd y) = exponentKernel (d⁻¹*u) y := by
  rcases (abs_le.mpr y.property).eq_or_lt with hy | hy
  · have he : scaleCoord hd y = y := by
      apply Subtype.ext
      simp [scaleCoord, hy]
    rw [he]
    simp only [scaleWeight, exponentKernel, outerPart, scaledOscillation, hy]
    norm_num
    ring
  · obtain ⟨x, rfl⟩ : ∃ x, coord x = y := ⟨_, inverse_coord hy⟩
    rw [scaleCoord_finite hd]
    by_cases hx : x = 0
    · subst x
      rw [zero_div, kernel_gaussian, kernel_gaussian, scaleWeight_finite hd]
      simp only [abs_zero, max_eq_left zero_le_one, max_eq_left hd.le]
      push_cast
      ring
    have hj : 0 < jumpEnergy x := lt_min (sq_pos_of_ne_zero hx) (abs_pos.mpr hx)
    apply mul_left_cancel₀ (show (jumpEnergy x : ℂ) ≠ 0 by exact_mod_cast hj.ne')
    rw [← mul_assoc, ← Complex.ofReal_mul, scale_energy_finite hd, kernel_finite, kernel_finite]
    unfold raw
    push_cast
    ring_nf


def scaled (η : EnergyMeasure) (hd : 0 < d) : EnergyMeasure :=
  let f := fun y => ENNReal.ofReal (scaleWeight d y)
  let μ := (η : Measure Coord).withDensity f
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal
    ((scaleWeight_continuous hd).integrable_of_hasCompactSupport
      (μ := (η : Measure Coord)) (HasCompactSupport.of_compactSpace _)).hasFiniteIntegral
  ⟨μ.map (scaleCoord hd), inferInstance⟩

theorem scaled_integral {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (η : EnergyMeasure) (hd : 0 < d) {f : Coord → G} (hf : Continuous f) :
    ∫ y, f y ∂(scaled η hd : Measure Coord) =
      ∫ y, scaleWeight d y • f (scaleCoord hd y) ∂(η : Measure Coord) := by
  rw [scaled]
  dsimp only [FiniteMeasure.toMeasure_mk]
  rw [integral_map (scaleCoord_continuous hd).measurable.aemeasurable
    hf.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
      (scaleWeight_continuous hd).measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (scaleWeight_pos hd _).le]

theorem energy_scaled (η : EnergyMeasure) (hd : 0 < d) :
    energy (scaled η hd) = ∫ y, scaleWeight d y ∂(η : Measure Coord) := by
  have h := scaled_integral η hd (continuous_const (y := (1:ℝ)))
  rw [energy_real]
  simpa only [integral_const, smul_eq_mul, mul_one] using h

theorem scaled_pos {η : EnergyMeasure} (hd : 0 < d) (hη : 0 < energy η) :
    0 < energy (scaled η hd) := by
  by_contra! hn
  have heq := le_antisymm hn (energy_nonneg _)
  rw [energy_scaled] at heq
  have hpos : (0 : Coord → ℝ) ≤ᵐ[η.toMeasure] scaleWeight d :=
    Eventually.of_forall fun _ => (scaleWeight_pos hd _).le
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hpos
    ((scaleWeight_continuous hd).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))).mp heq
  have hnull : (η : Measure Coord) univ = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hzero] with y hy
    exact False.elim ((scaleWeight_pos hd y).ne' hy)
  rw [energy_real, Measure.real, hnull, ENNReal.toReal_zero] at hη
  exact (lt_irrefl _ hη)

theorem supported_scaled {η : EnergyMeasure} {r : ℝ} (hd : 0 < d)
    (hs : Supported η r) : Supported (scaled η hd) (r / d) := by
  unfold Supported scaled
  dsimp only [FiniteMeasure.toMeasure_mk]
  rw [ae_map_iff (scaleCoord_continuous hd).measurable.aemeasurable
    (measurableSet_le (by fun_prop) (by fun_prop)),
    ae_withDensity_iff (scaleWeight_continuous hd).measurable.ennreal_ofReal]
  filter_upwards [hs] with y hy
  intro _
  dsimp only [scaleCoord]
  have hx := positive_sum hd y
  rw [abs_div, abs_of_pos hx]
  set z := d*(1-|y.val|) + |y.val|
  have heq : 1 - |y.val| / z = d*(1-|y.val|)/z := by
    field_simp
    unfold z
    ring
  rw [heq, ← mul_div_assoc, div_le_div_iff_of_pos_right hx, neg_mul,
    ← mul_assoc, div_mul_cancel₀ _ hd.ne', ← neg_mul]
  exact hy

def scaleLaw (P : ProbabilityMeasure ℝ) (d : ℝ) : ProbabilityMeasure ℝ :=
  P.map (fun x => d⁻¹ * x)

theorem law_scaled {η : EnergyMeasure} {P : ProbabilityMeasure ℝ} {r : ℝ}
    (hd : 0 < d) (hP : Law η r P) : Law (scaled η hd) (r / d) (scaleLaw P d) := by
  intro u
  rw [scaleLaw, ProbabilityMeasure.toMeasure_map, charFun_map_mul, hP, characteristic,
    characteristic, scaled_integral η hd (kernel_continuous u)]
  simp only [Complex.real_smul, scale_kernel, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_inv]
  ring_nf

theorem failure_scaled (P : ProbabilityMeasure ℝ) (hd : 0 < d) :
    failure (scaleLaw P d) = failure P := by
  have heq : (fun x : ℝ => d⁻¹*x) ⁻¹' Iio 0 = Iio 0 := by
    ext x
    simp only [mem_preimage, mem_Iio]
    simpa using (show d⁻¹ * x < d⁻¹ * 0 ↔ x < 0 from mul_lt_mul_iff_right₀ (inv_pos.mpr hd))
  rw [failure, failure, scaleLaw, Measure.real, Measure.real, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply (by fun_prop) measurableSet_Iio, heq]


private theorem scaleWeight_bounds (hd : 1 ≤ d) (y : Coord) :
    1 / d^2 ≤ scaleWeight d y ∧ scaleWeight d y ≤ 1 / d := by
  have hp := zero_lt_one.trans_le hd
  have h := positive_max hp y
  have ht : |y.val| ≤ 1 := abs_le.mpr y.property
  have hmax : max (1-|y.val|) |y.val| ≤ max (d*(1-|y.val|)) |y.val| :=
    max_le_max (le_mul_of_one_le_left (sub_nonneg.mpr ht) hd) le_rfl
  have hmax' : max (d*(1-|y.val|)) |y.val| ≤ d * max (1-|y.val|) |y.val| := by
    rw [mul_max_of_nonneg _ _ hp.le]
    exact max_le_max le_rfl (le_mul_of_one_le_left (abs_nonneg _) hd)
  unfold scaleWeight
  constructor
  · rw [div_le_div_iff₀ (sq_pos_of_pos hp) (mul_pos hp h)]
    linarith only [mul_le_mul_of_nonneg_left hmax' hp.le]
  · rw [div_le_div_iff₀ (mul_pos hp h) hp]
    linarith only [mul_le_mul_of_nonneg_left hmax hp.le]

theorem energy_scale_bounds (η : EnergyMeasure) (hd : 1 ≤ d) :
    energy η / d ^ 2 ≤ ∫ y, scaleWeight d y ∂(η : Measure Coord) ∧
    (∫ y, scaleWeight d y ∂(η : Measure Coord)) ≤ energy η / d := by
  have h := (scaleWeight_continuous (zero_lt_one.trans_le hd)).integrable_of_hasCompactSupport
    (μ := (η : Measure Coord)) (HasCompactSupport.of_compactSpace _)
  have h1 := integral_mono (integrable_const (1 / d ^ 2)) h (fun y => (scaleWeight_bounds hd y).1)
  have h2 := integral_mono h (integrable_const (1 / d)) (fun y => (scaleWeight_bounds hd y).2)
  rw [energy_real]
  simpa only [integral_const, smul_eq_mul, ← mul_div_assoc, mul_one] using And.intro h1 h2

/-- Continuously rescale a model of energy at least one to obtain a model of energy exactly
one. -/
theorem unit_rescale {η : EnergyMeasure} (hE : 1 ≤ energy η) :
    ∃ (d : ℝ) (hd : 0 < d), 1 ≤ d ∧ energy (scaled η hd) = 1 ∧ energy η ≤ d^2 := by
  let M := fun z : ℝ => ∫ y, scaleWeight (max 1 z) y ∂(η : Measure Coord)
  have hcont : Continuous M := by
    have hc : Continuous (fun p : ℝ × Coord => scaleWeight (max 1 p.1) p.2) := by
      unfold scaleWeight
      refine Continuous.div (by fun_prop) (by fun_prop) (fun p => ?_)
      have hp : 0 < max 1 p.1 := lt_max_of_lt_left zero_lt_one
      exact (mul_pos hp (positive_max hp p.2)).ne'
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := (η : Measure Coord)) (f := fun z => scaleWeight (max 1 z)) hc isCompact_univ
  have hsmall : M (energy η) ≤ 1 := by
    unfold M
    rw [max_eq_right hE]
    exact (energy_scale_bounds η hE).2.trans_eq (div_self (zero_lt_one.trans_le hE).ne')
  have hlarge : 1 ≤ M 1 := by
    unfold M
    rw [max_self]
    exact hE.trans (by simpa only [one_pow, div_one] using (energy_scale_bounds η le_rfl).1)
  obtain ⟨z, hz, hval⟩ := intermediate_value_Icc' hE hcont.continuousOn
    (show (1 : ℝ) ∈ Icc _ _ from ⟨hsmall, hlarge⟩)
  have hp := zero_lt_one.trans_le hz.1
  unfold M at hval
  rw [max_eq_right hz.1] at hval
  exact ⟨z, hp, hz.1, (energy_scaled η hp).trans hval,
    (div_le_one (sq_pos_of_pos hp)).mp ((energy_scale_bounds η hz.1).1.trans_eq hval)⟩

end

end LargeKT.Canonical

