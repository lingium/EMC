module

public import LargeKT.CanonicalContact
public import LargeKT.ZeroEquality

/-!
# Compound Poisson perturbations

For arbitrary probability laws of individual increments, retain the zero-jump and
one-jump terms of the Poisson series. The remaining mass is uniformly quadratic.
-/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def iterateLaw (P Q : ProbabilityMeasure ℝ) : ℕ → ProbabilityMeasure ℝ
  | 0 => P
  | n+1 => addLaw Q (iterateLaw P Q n)

theorem iterate_fourier (P Q : ProbabilityMeasure ℝ) (n : ℕ) (u : ℝ) :
    charFun (iterateLaw P Q n : Measure ℝ) u =
      charFun (P : Measure ℝ) u * charFun (Q : Measure ℝ) u ^ n := by
  induction n with
  | zero => simp [iterateLaw]
  | succ n ih => rw [iterateLaw, addLaw_characteristic, ih, pow_succ]; ring

def cloud (P Q : ProbabilityMeasure ℝ) (a : ℝ≥0) : ProbabilityMeasure ℝ :=
  ⟨Measure.sum (fun n => poissonMeasure a {n} • (iterateLaw P Q n : Measure ℝ)), by
    constructor
    rw [Measure.sum_apply _ MeasurableSet.univ]
    simp only [smul_apply, smul_eq_mul, measure_univ, mul_one, poissonMeasure_singleton]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity)
      (hasSum_one_poissonMeasure a).summable, (hasSum_one_poissonMeasure a).tsum_eq,
      ENNReal.ofReal_one]⟩

theorem wave_integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (u : ℝ) :
    Integrable (fun x => Complex.exp (↑(inner ℝ x u)*Complex.I)) μ :=
  Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun _ =>
    (Complex.norm_exp_ofReal_mul_I _).le)

theorem cloud_fourier (P Q : ProbabilityMeasure ℝ) (a : ℝ≥0) (u : ℝ) :
    charFun (cloud P Q a : Measure ℝ) u =
      charFun (P : Measure ℝ) u * Complex.exp ((a : ℂ)*(charFun (Q : Measure ℝ) u - 1)) := by
  have hi := wave_integrable (cloud P Q a : Measure ℝ) u
  rw [cloud, ProbabilityMeasure.coe_mk] at hi
  rw [cloud, ProbabilityMeasure.coe_mk, charFun_apply, integral_sum_measure hi]
  let z := charFun (Q : Measure ℝ) u
  calc
    _ = charFun (P : Measure ℝ) u * (Complex.exp (-(a : ℂ)) *
          ∑' n : ℕ, ((a : ℂ)*z)^n / n.factorial) := by
      rw [← tsum_mul_left, ← tsum_mul_left]
      refine tsum_congr fun n => ?_
      rw [integral_smul_measure, ← Measure.real, poissonMeasure_real_singleton,
        ← charFun_apply, iterate_fourier, Complex.real_smul]
      unfold z
      push_cast
      ring
    _ = _ := by
      rw [(NormedSpace.expSeries_div_hasSum_exp ((a : ℂ)*z)).tsum_eq, ← Complex.exp_eq_exp_ℂ,
        ← Complex.exp_add]
      unfold z
      ring_nf

theorem cloud_commute (P Q R : ProbabilityMeasure ℝ) (a : ℝ≥0) :
    addLaw R (cloud P Q a) = cloud (addLaw R P) Q a := by
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext_of_charFun
  ext1 t
  rw [addLaw_characteristic, cloud_fourier, cloud_fourier, addLaw_characteristic, mul_assoc]

theorem cloud_first (P Q : ProbabilityMeasure ℝ) (a : ℝ≥0) {A : Set ℝ} (hA : MeasurableSet A) :
    Real.exp (-↑a) * ((P : Measure ℝ).real A + ↑a * (addLaw Q P : Measure ℝ).real A) ≤
      (cloud P Q a : Measure ℝ).real A := by
  let f := fun n : ℕ => poissonMeasure a {n} * (iterateLaw P Q n : Measure ℝ) A
  have hlow : f 0 + f 1 ≤ (cloud P Q a : Measure ℝ) A := by
    rw [cloud, ProbabilityMeasure.coe_mk, Measure.sum_apply _ hA]
    simp only [smul_apply, smul_eq_mul]
    simpa [f] using sum_le_tsum (s := ({0,1} : Finset ℕ)) (f := f)
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hlow
  have hfin (n : ℕ) : f n ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ENNReal.toReal_add (hfin 0) (hfin 1)] at h
  unfold f at h
  have hp (n : ℕ) : (poissonMeasure a {n}).toReal =
      Real.exp (-↑a) * (a : ℝ)^n / n.factorial := poissonMeasure_real_singleton a n
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, hp, hp] at h
  simp only [iterateLaw, pow_zero, pow_one, mul_one, Nat.factorial_zero, Nat.factorial_one,
    Nat.cast_one, div_one] at h
  unfold Measure.real
  linarith only [h]


theorem cloud_remainder (P Q : ProbabilityMeasure ℝ) (a : ℝ≥0) :
    |failure (cloud P Q a) - failure P -
      (a : ℝ) * (failure (addLaw Q P) - failure P)| ≤ (a : ℝ)^2 := by
  have h (A : Set ℝ) (hA : MeasurableSet A) :
      (1-(a : ℝ)) * ((P : Measure ℝ).real A + a * (addLaw Q P : Measure ℝ).real A) ≤
        (cloud P Q a : Measure ℝ).real A := by
    exact (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-(a : ℝ))])
      (add_nonneg measureReal_nonneg (mul_nonneg a.property measureReal_nonneg))).trans
      (cloud_first P Q a hA)
  have hl := h _ (measurableSet_Iio (a := (0:ℝ)))
  have hu := h _ (measurableSet_Iio (a := (0:ℝ))).compl
  simp only [measureReal_compl measurableSet_Iio, probReal_univ] at hu
  unfold failure
  rw [abs_le]
  constructor
  · linarith only [hl, mul_le_mul_of_nonneg_left
      (measureReal_le_one (μ := (addLaw Q P : Measure ℝ)) (s := Set.Iio 0)) (sq_nonneg (a : ℝ))]
  · linarith only [hu, mul_nonneg (sq_nonneg (a : ℝ))
      (measureReal_nonneg (μ := (addLaw Q P : Measure ℝ)) (s := Set.Iio 0))]

theorem cloud_change (P Q : ProbabilityMeasure ℝ) (a : ℝ≥0) :
    |failure (cloud P Q a) - failure P| ≤ (a : ℝ) := by
  have h (A : Set ℝ) (hA : MeasurableSet A) :
      (P : Measure ℝ).real A - a ≤ (cloud P Q a : Measure ℝ).real A := by
    refine le_trans ?_ (cloud_first P Q a hA)
    have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(a : ℝ)))
      (measureReal_nonneg (μ := (P : Measure ℝ)) (s := A))
    have h2 := mul_le_mul_of_nonneg_left (measureReal_le_one (μ := (P : Measure ℝ)) (s := A)) a.property
    have h3 := mul_nonneg (Real.exp_pos (-(a : ℝ))).le (mul_nonneg a.property
      (measureReal_nonneg (μ := (addLaw Q P : Measure ℝ)) (s := A)))
    rw [mul_add]
    rw [add_mul, neg_mul, one_mul] at h1
    rw [mul_one] at h2
    exact le_trans ((sub_le_sub le_rfl h2).trans ((sub_eq_neg_add ..).le.trans h1))
      (le_add_of_nonneg_right h3)
  have hl := h _ (measurableSet_Iio (a := (0:ℝ)))
  have hu := h _ (measurableSet_Iio (a := (0:ℝ))).compl
  simp only [measureReal_compl measurableSet_Iio, probReal_univ] at hu
  unfold failure
  rw [abs_le]
  constructor <;> linarith

/-- Signed window probability for adding a jump of amplitude `x`. -/
def gain (P : ProbabilityMeasure ℝ) (x : ℝ) :=
  failure P - (P : Measure ℝ).real (Set.Iio (-x))

theorem gain_measurable (P : ProbabilityMeasure ℝ) : Measurable (gain P) := by
  have h : Monotone (gain P) := by
    intro x y hxy
    exact sub_le_sub le_rfl (measureReal_mono (Set.Iio_subset_Iio (neg_le_neg hxy)))
  exact h.measurable

theorem gain_integrable (P : ProbabilityMeasure ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (gain P) μ := by
  refine Integrable.of_bound (gain_measurable P).aestronglyMeasurable 1 ?_
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, gain, failure, abs_le]
  constructor <;> linarith [measureReal_nonneg (μ := (P : Measure ℝ)) (s := Set.Iio 0),
    measureReal_nonneg (μ := (P : Measure ℝ)) (s := Set.Iio (-x)),
    measureReal_le_one (μ := (P : Measure ℝ)) (s := Set.Iio 0),
    measureReal_le_one (μ := (P : Measure ℝ)) (s := Set.Iio (-x))]

theorem gain_average (P Q : ProbabilityMeasure ℝ) :
    ∫ x, gain P x ∂(Q : Measure ℝ) = failure P - failure (addLaw Q P) := by
  have hi : Integrable (fun x => (P : Measure ℝ).real (Set.Iio (-x))) (Q : Measure ℝ) := by
    have h := (integrable_const (failure P)).sub (gain_integrable P (Q : Measure ℝ))
    change Integrable (fun x => failure P - gain P x) _ at h
    simpa only [gain, sub_sub_cancel] using h
  unfold gain
  rw [integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
  congr 1
  rw [failure, addLaw, Measure.coe_toProbabilityMeasure, ← integral_indicator_one measurableSet_Iio,
    integral_conv (show Integrable ((Set.Iio (0:ℝ)).indicator (1 : ℝ → ℝ))
      ((Q : Measure ℝ) ∗ (P : Measure ℝ)) from (integrable_const _).indicator measurableSet_Iio)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← integral_indicator_one measurableSet_Iio]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h : x+y < 0 ↔ y < -x := by constructor <;> intro h <;> linarith
  simp [Set.indicator, h]

end

end LargeKT.Canonical

