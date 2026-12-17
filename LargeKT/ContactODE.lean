module

public import LargeKT.ExponentialTest

/-! The contact windows imply the differential comparison hypotheses. -/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace LargeKT.Canonical

noncomputable section

open Barrier

def negativeVar (R : VarianceMeasure) := (R:Measure ℝ).real (Iio 0)
def totalVar (R : VarianceMeasure) := (R:Measure ℝ).real univ

theorem negativeVar_nonneg (R : VarianceMeasure) : 0 ≤ negativeVar R := measureReal_nonneg

theorem negativeVar_le (R : VarianceMeasure) : negativeVar R ≤ totalVar R :=
  measureReal_mono (subset_univ _)

private def lowerSlope (s z : ℝ) := (1-Real.exp (-s))*(1-below 0 z)

private theorem lowerSlope_int (R : VarianceMeasure) (s : ℝ) :
    Integrable (lowerSlope s) (R:Measure ℝ) := by
  have h : Integrable (fun z => 1-below 0 z) (R:Measure ℝ) :=
    (integrable_const _).sub (below_int ..)
  exact h.const_mul _

private theorem lowerSlope_mean (R : VarianceMeasure) (s : ℝ) :
    ∫ z, lowerSlope s z ∂(R:Measure ℝ) = (totalVar R - negativeVar R)*(1-Real.exp (-s)) := by
  unfold lowerSlope
  rw [integral_const_mul, integral_sub (integrable_const _) (below_int ..), integral_const,
    smul_eq_mul, mul_one, below_average, mul_comm]
  rfl

variable {P : ProbabilityMeasure ℝ} {R : VarianceMeasure} {ρ s w : ℝ}

theorem Stationary.slope_lower (h : Stationary P R ρ) (hs : 0 ≤ s) :
    contactSlope (totalVar R) (negativeVar R) intensity ρ s ≤ totalSlope R ρ s := by
  have hi : Integrable (fun z => lowerSlope s z + s * below 0 z) (R:Measure ℝ) :=
    (lowerSlope_int ..).add ((below_int ..).const_mul _)
  have h1 : (∫ z, lowerSlope s z + s * below 0 z ∂(R:Measure ℝ)) ≤ internalSlope R s := by
    refine integral_mono_ae hi (h.slope_integrable s) ?_
    filter_upwards [h.actual] with z hz
    simp only [lowerSlope,below_formula]
    split
    · rename_i hn
      have hx : s ≤ jumpSlope z s := by
        simpa using jumpSlope_neg_lower (s := s) (neg_nonneg.mpr hn.le)
      simpa using hx
    · simpa using jumpSlope_lower hz.2.1 hs
  rw [integral_add (lowerSlope_int ..) ((below_int ..).const_mul _), lowerSlope_mean,
    integral_const_mul, below_average, mul_comm s] at h1
  exact add_le_add_left h1 _

theorem Stationary.internal_flux (h : Stationary P R ρ) (hs : 0 ≤ s) :
    ∫ z, expFlux P s z ∂(R:Measure ℝ) ≤
      (lap (strictPart P) s + ρ * failure P) * internalSlope R s -
        (ρ*failure P)*((totalVar R-negativeVar R)*(1-Real.exp (-s))) := by
  let B := lap (strictPart P) s
  have hpos := mul_pos h.pos h.fail
  have hbound (z : ℝ) (hz : -ρ ≤ z ∧ z ≤ 1 ∧ gain P z = failure P * z) :
      expFlux P s z ≤ (B + ρ*failure P)*jumpSlope z s - (ρ*failure P)*lowerSlope s z := by
    rw [lowerSlope,below_formula]
    split
    · rename_i hn
      have hj : s ≤ jumpSlope z s := by
        simpa using jumpSlope_neg_lower (s := s) (neg_nonneg.mpr hn.le)
      have hx : -gain P z ≤ ρ * failure P := by
        rw [hz.2.2]
        linarith only [mul_le_mul_of_nonneg_left hz.1 h.fail.le]
      refine (flux_negative_shift h.law.exp hs hn).trans ?_
      unfold B
      linarith only [mul_le_mul_of_nonneg_left hx (hs.trans hj)]
    · rename_i hn
      refine (flux_positive_shift h.law.exp hs (not_lt.mp hn)).trans ?_
      unfold B
      linarith only [mul_le_mul_of_nonneg_left (jumpSlope_lower hz.2.1 hs) hpos.le]
  have hi : Integrable (fun z => (B + ρ*failure P)*jumpSlope z s -
      (ρ*failure P)*lowerSlope s z) (R:Measure ℝ) :=
    ((h.slope_integrable s).const_mul _).sub ((lowerSlope_int ..).const_mul _)
  have he := integral_mono_ae (h.flux_integrable s) hi (h.actual.mono hbound)
  rw [integral_sub ((h.slope_integrable s).const_mul _) ((lowerSlope_int ..).const_mul _),
    integral_const_mul, integral_const_mul, lowerSlope_mean] at he
  exact he

private theorem external_flux (h : Stationary P R ρ) (hs : 0 ≤ s)
    (hw : -gain P (-ρ) = failure P*w) :
    intensity * ρ^2 * expFlux P s (-ρ) ≤ intensity * ρ * (Real.exp (ρ*s) - 1) *
      (lap (strictPart P) s + failure P*w) := by
  have h1 := flux_negative_shift h.law.exp hs (neg_neg_of_pos h.pos)
  rw [sub_eq_add_neg, hw] at h1
  rw [← external_slope h.pos]
  exact (mul_le_mul_of_nonneg_left h1 (mul_nonneg intensity_pos.le (sq_nonneg ρ))).trans_eq (by ring)

theorem Stationary.force_upper (h : Stationary P R ρ) (hs : 0 ≤ s)
    (hw : -gain P (-ρ) = failure P*w) :
    lapDeriv (strictPart P) s / failure P - totalSlope R ρ s *
      (lap (strictPart P) s / failure P) ≤
      contactSource (totalVar R) (negativeVar R) intensity ρ w s +
      ρ*(totalSlope R ρ s - contactSlope (totalVar R) (negativeVar R) intensity ρ s) := by
  rw [← mul_div_assoc, ← sub_div, div_le_iff₀ h.fail]
  have h1 := h.short_identity s
  have h2 := h.internal_flux hs
  have h3 := external_flux h hs hw
  unfold contactSource contactSlope totalSlope totalVar
  unfold totalVar at h2
  linarith only [h1,h2,h3,congrArg (fun x => intensity*ρ*x) hw]

theorem Stationary.no_barrier (h : Stationary P R ρ)
    (hw : -gain P (-ρ) = failure P*w) :
    ¬ ∃ (B d : ℝ → ℝ) (M : ℝ), B 0 = (1 - failure P) / failure P ∧
      (∀ s, 0 ≤ s → HasDerivAt B (d s) s) ∧ (∀ s, 0 ≤ s → |B s| ≤ M) ∧
      (∀ s, 0 ≤ s → ρ ≤ B s) ∧
      (∀ s, 0 ≤ s → contactSource (totalVar R) (negativeVar R) intensity ρ w s <
        contactSlope (totalVar R) (negativeVar R) intensity ρ s * B s - d s) := by
  let K := fun s => Real.log (lap (P:Measure ℝ) s)
  let T := fun s => lap (strictPart P) s / failure P
  let t := fun s => lapDeriv (strictPart P) s / failure P
  have hK0 : K 0 = 0 := by simp [K,lap]
  have hT0 : T 0 = 1 := by
    unfold T lap strictPart
    simp only [neg_zero, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
    exact div_self h.fail.ne'
  have hT (s : ℝ) (_ : 0 ≤ s) : HasDerivAt T (t s) s :=
    (lap_deriv (μ := strictPart P) (fun u => (h.law.exp u).integrableOn) s).div_const _
  have hr (s : ℝ) (hs : 0 ≤ s) : |Real.exp (K s) - failure P * T s| ≤ 1 := by
    simpa only [K,T,lap,strictPart,transform,conditionalTransform,one_mul] using
      transform_remainder h.fail zero_lt_one hs (by simpa only [one_mul] using h.law.exp (-s))
  exact no_contact_barrier_of_laplace h.fail intensity_pos h.pos (negativeVar_nonneg R) (negativeVar_le R)
    hK0 hT0 (fun s _ => h.log_derivative s) hT hr
    (fun _ hs => h.slope_lower hs) (fun _ hs => h.force_upper hs hw)

end

end LargeKT.Canonical

