module

public import LargeKT.CanonicalMinimum

/-!
# From windows at a minimizer to the two phases

Define the Laplace transform on the strictly negative half-line, the conditional
transform and the positive windows on the minimizer's own probability space. State
the probabilistic estimates separately from the analytic comparison.
-/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace LargeKT.Canonical

noncomputable section

/-- The original variable is `X-Z` with unit external jump size. Scale it by `ρ`. -/
def transform (P : ProbabilityMeasure ℝ) (ρ s : ℝ) :=
  Real.log (∫ x, Real.exp (-s*(ρ*x)) ∂(P : Measure ℝ))

def conditionalTransform (P : ProbabilityMeasure ℝ) (ρ s : ℝ) :=
  (∫ x in Iio 0, Real.exp (-s*(ρ*x)) ∂(P : Measure ℝ)) / failure P

def positiveWindow (P : ProbabilityMeasure ℝ) (ρ z : ℝ) :=
  (P : Measure ℝ).real {x | 0 ≤ ρ*x ∧ ρ*x < z} / failure P

theorem positiveWindow_measurable (P : ProbabilityMeasure ℝ) (ρ : ℝ) :
    Measurable (positiveWindow P ρ) := by
  have hmono : Monotone (positiveWindow P ρ) := by
    intro a b hab
    exact div_le_div_of_nonneg_right
      (measureReal_mono fun _ hx => ⟨hx.1, hx.2.trans_le hab⟩) measureReal_nonneg
  exact hmono.measurable

@[simp] theorem transform_zero (P : ProbabilityMeasure ℝ) (ρ : ℝ) :
    transform P ρ 0 = 0 := by simp [transform]

theorem conditionalTransform_zero {P : ProbabilityMeasure ℝ} (hF : 0 < failure P) (ρ : ℝ) :
    conditionalTransform P ρ 0 = 1 := by
  unfold conditionalTransform
  simp only [neg_zero, zero_mul, Real.exp_zero, setIntegral_const, smul_eq_mul, mul_one]
  exact div_self hF.ne'

/-- The contribution of the nonnegative half-line to the transform lies between zero and
one. -/
theorem transform_remainder {P : ProbabilityMeasure ℝ} (hF : 0 < failure P)
    {ρ s : ℝ} (hr : 0 < ρ) (hs : 0 ≤ s)
    (hint : Integrable (fun x => Real.exp (-s*(ρ*x))) (P : Measure ℝ)) :
    |Real.exp (transform P ρ s) - failure P * conditionalTransform P ρ s| ≤ 1 := by
  let f := fun x => Real.exp (-s*(ρ*x))
  have hp : 0 < ∫ x, f x ∂(P : Measure ℝ) := by
    rw [integral_pos_iff_support_of_nonneg (fun x => (Real.exp_pos _).le) hint]
    have he : Function.support f = univ := Set.eq_univ_of_forall (fun _ => (Real.exp_pos _).ne')
    rw [he, measure_univ]
    exact zero_lt_one
  unfold transform conditionalTransform
  rw [Real.exp_log hp, mul_div_cancel₀ _ hF.ne',
    ← integral_add_compl (measurableSet_Iio (a := (0:ℝ))) hint, add_sub_cancel_left,
    compl_Iio, abs_of_nonneg (setIntegral_nonneg measurableSet_Ici (fun _ _ => (Real.exp_pos _).le))]
  refine (setIntegral_mono_on hint.integrableOn (integrable_const _).integrableOn
    measurableSet_Ici (fun x hx => Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (mul_nonneg hr.le hx)))).trans ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]
  exact measureReal_le_one

/-- Separate the two sides in the scaled coordinates. Assign the Gaussian variance at zero
to the nonpositive side. The window conditions require jump sizes in `[-ρ,1]` and
`ρ ≤ 1`. -/
def positivePart (η : EnergyMeasure) : Measure ℝ :=
  ((η : Measure Coord).restrict {y | 0 < y.val}).map (fun y => y.val / (1 - |y.val|))

def negativePart (η : EnergyMeasure) : Measure ℝ :=
  ((η : Measure Coord).restrict {y | y.val ≤ 0}).map (fun y => -y.val / (1 - |y.val|))

instance (η : EnergyMeasure) : IsFiniteMeasure (positivePart η) := by
  unfold positivePart
  infer_instance

instance (η : EnergyMeasure) : IsFiniteMeasure (negativePart η) := by
  unfold negativePart
  infer_instance

open Barrier

/-- The probabilistic input at a contact minimizer. The same minimizing law determines both
the transforms and the windows. This statement is an explicit hypothesis here. -/
def ContactWindowEstimates : Prop :=
  ∀ m : Minimizer, ∃ (ρ : ℝ) (hr : 0 < ρ),
    let η := scaled m.η (inv_pos.mpr hr)
    let μ := positivePart η
    let ν := negativePart η
    let v := μ.real univ + ν.real univ
    let b := ν.real univ
    let W := positiveWindow m.P ρ
    let w := W ρ
    let K := transform m.P ρ
    let T := conditionalTransform m.P ρ
    ρ ≤ 1 ∧ 0 < v ∧
    (∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) ∧ (∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) ρ) ∧
    (∀ᵐ z ∂ν, 0 ≤ W z ∧ W z ≤ z) ∧ ρ ≤ w ∧
    (∀ s, 0 ≤ s → Integrable (fun x => Real.exp (-s*(ρ*x))) (m.P : Measure ℝ)) ∧
    (∀ s, 0 ≤ s → DifferentiableAt ℝ K s) ∧ (∀ s, 0 ≤ s → DifferentiableAt ℝ T s) ∧
    (∀ s, 0 ≤ s → deriv K s = (∫ u, jumpSlope u s ∂μ) + (∫ z, jumpSlope (-z) s ∂ν) +
      intensity * ρ * Real.exp (ρ * s)) ∧
    (∀ s, 0 ≤ s → deriv T s - deriv K s * T s ≤ v +
      (∫ z, W z * jumpSlope (-z) s ∂ν) + intensity * ρ * w * Real.exp (ρ * s)) ∧
    (v + intensity*ρ*(1+w))^2 ≤ v + ρ*b +
      intensity*ρ*(v + intensity*ρ*(1+w)) + intensity*ρ^2*(1+w) ∧
    ρ / intensity ≤ positiveMean ρ v ∧
    (ρ ≤ 0.64 * Real.sqrt v → (1 - Real.exp (-1)) * v / (positiveMean ρ v - 0.168 * ρ)
      ≤ intensity * ((1 - failure m.P) / failure m.P - w))

theorem unit_strict_of_window_estimates (hzero : ZeroEquality)
    (hc : ContactWindowEstimates) : UnitStrict := by
  by_contra hbad
  obtain ⟨m⟩ := minimum_of_not_unit_strict hzero hbad
  obtain ⟨ρ, hr, _, hv, hμ, hν, hW, hw, hint, hK, hT, hk, ht, hm, hL, hcost⟩ := hc m
  let η := scaled m.η (inv_pos.mpr hr)
  let μ := positivePart η
  let ν := negativePart η
  let v := μ.real univ + ν.real univ
  have hpos : μ.real univ = v - ν.real univ := by unfold v; ring
  exact m.upper.not_gt <| strict_contact_of_window_moments m.lower hr hv hμ hν hpos rfl
    (positiveWindow_measurable m.P ρ) hW hw (transform_zero _ _)
    (conditionalTransform_zero m.lower _) (fun s hs => (hK s hs).hasDerivAt)
    (fun s hs => (hT s hs).hasDerivAt) (fun s hs => transform_remainder m.lower hr hs (hint s hs))
    hk ht hm (fun _ => hL) (fun _ => hcost)

theorem scalar_stability_of_window_estimates (hzero : ZeroEquality)
    (hc : ContactWindowEstimates) (happrox : ScalarCharacteristicApproximation) :
    ScalarStability :=
  scalar_stability_of_characteristic hzero (unit_strict_of_window_estimates hzero hc) happrox

end

end LargeKT.Canonical

