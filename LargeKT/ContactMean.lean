module

public import LargeKT.Ramp

/-! Recovering the exact strict conditional first moment from the contact slope. -/

@[expose] public section

open Filter Topology MeasureTheory Set

namespace LargeKT.Canonical

noncomputable section

open Barrier

def negativeFirst (P : ProbabilityMeasure ℝ) := ∫ x in Iio (0:ℝ), -x ∂(P:Measure ℝ)

def response (P : ProbabilityMeasure ℝ) (ρ : ℝ) :=
  (∫ x, (-intensity*ρ-x) * below 0 x ∂(P : Measure ℝ)) -
  intensity*ρ^2*(gain P (-ρ) / (-ρ))

variable {P : ProbabilityMeasure ℝ} {ρ : ℝ} {R : VarianceMeasure}
  {a : ℝ → ℝ} {ε : ℝ}

theorem response_tendsto (h : Stationary P R ρ) (ha : Approximates P a) :
    Tendsto (fun ε => ∫ z, jumpAverage P (band (a ε) ε) z ∂(R : Measure ℝ))
      (𝓝[>] 0) (𝓝 (response P ρ)) := by
  have hm := ha.centered h.law.exp (-intensity*ρ)
  have hlim := hm.sub ((ha.jump (neg_ne_zero.mpr h.pos.ne')).const_mul (intensity*ρ^2))
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hx : Integrable (fun x => -intensity*ρ-x) (P:Measure ℝ) :=
    (integrable_const _).sub h.law.exp.first
  have h1 := h.split (ramp_primitive (a ε) ε) (band_measurable _ _) (band_int ..)
    (hx.mul_bdd (ramp_measurable ..).aestronglyMeasurable (Eventually.of_forall (ramp_norm he _)))
  rw [h1, add_sub_cancel_right]

theorem response_upper (h : Stationary P R ρ) : response P ρ ≤ (R:Measure ℝ).real univ * failure P := by
  let g := fun (ε z : ℝ) => max (failure P) (jumpAverage P (band (-ε) ε) z)
  have hg (ε : ℝ) : Integrable (g ε) (R : Measure ℝ) :=
    (integrable_const _).sup (stationary_integrable h (band_int ..))
  have ht : Tendsto (fun ε => ∫ z, g ε z ∂(R : Measure ℝ)) (𝓝[>] 0)
      (𝓝 ((R:Measure ℝ).real univ * failure P)) := by
    rw [← smul_eq_mul, ← integral_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2 * failure P)
      (Eventually.of_forall fun ε => (hg ε).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε he
      filter_upwards [h.band_upper he] with z hz
      have hp : 0 ≤ g ε z := h.fail.le.trans (le_max_left ..)
      rw [Real.norm_eq_abs, abs_of_nonneg hp]
      exact max_le (by linarith [h.fail]) hz
    · filter_upwards [h.actual] with z hz
      by_cases hzero : z = 0
      · subst z
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε he
        exact (max_eq_left (h.left_origin he)).symm
      · have hlim := (left_approximates P).jump hzero
        rw [hz.2.2, mul_div_cancel_right₀ _ hzero] at hlim
        simpa only [max_self] using (tendsto_const_nhds (x := failure P)).max hlim
  exact le_of_tendsto_of_tendsto' (response_tendsto h (left_approximates P)) ht fun ε =>
    integral_mono (stationary_integrable h (band_int ..)) (hg ε) (fun _ => le_max_right ..)

private theorem response_lower_aux (h : Stationary P R ρ) (ha : Approximates P a)
    (hz : ∀ᵐ z ∂(R : Measure ℝ), z = 0 →
      ∀ᶠ ε in 𝓝[>] 0, failure P ≤ jumpAverage P (band (a ε) ε) z) :
    (R:Measure ℝ).real univ * failure P ≤ response P ρ := by
  let g := fun (ε z : ℝ) => min (failure P) (jumpAverage P (band (a ε) ε) z)
  have hg (ε : ℝ) : Integrable (g ε) (R : Measure ℝ) :=
    (integrable_const _).inf (stationary_integrable h (band_int ..))
  have ht : Tendsto (fun ε => ∫ z, g ε z ∂(R : Measure ℝ)) (𝓝[>] 0)
      (𝓝 ((R:Measure ℝ).real univ * failure P)) := by
    rw [← smul_eq_mul, ← integral_const]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => failure P)
      (Eventually.of_forall fun ε => (hg ε).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε he
      exact Eventually.of_forall fun z => by
        have hp : 0 ≤ g ε z := le_min h.fail.le (jumpAverage_nonneg _ (band_nonneg he _) _)
        rw [Real.norm_eq_abs, abs_of_nonneg hp]
        exact min_le_left ..
    · filter_upwards [h.actual, hz] with z hact hz'
      by_cases hzero : z = 0
      · exact tendsto_const_nhds.congr' ((hz' hzero).mono fun _ h => (min_eq_left h).symm)
      · have hlim := ha.jump hzero
        rw [hact.2.2, mul_div_cancel_right₀ _ hzero] at hlim
        simpa only [min_self] using (tendsto_const_nhds (x := failure P)).min hlim
  exact le_of_tendsto_of_tendsto' ht (response_tendsto h ha) fun ε =>
    integral_mono (hg ε) (stationary_integrable h (band_int ..)) (fun _ => min_le_right ..)

theorem response_lower (h : Stationary P R ρ) : (R:Measure ℝ).real univ * failure P ≤ response P ρ := by
  by_cases h0 : (R : Measure ℝ) {0} = 0
  · refine response_lower_aux h (left_approximates P) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp h0] with z hz
    exact fun he => False.elim (hz he)
  · refine response_lower_aux h (right_approximates (h.no_atoms h0)) ?_
    refine Eventually.of_forall fun z hz => ?_
    subst z
    filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds h.pos).filter_mono nhdsWithin_le_nhds]
      with ε he he'
    exact h.right_origin he he'.le

theorem Stationary.mean_identity (h : Stationary P R ρ) :
    negativeFirst P = failure P * ((R : Measure ℝ).real univ + intensity*ρ) -
      intensity*ρ * gain P (-ρ) := by
  have he := le_antisymm (response_upper h) (response_lower h)
  have h1 : (∫ x, (-intensity*ρ-x) * below 0 x ∂(P:Measure ℝ)) =
      -intensity*ρ * failure P + negativeFirst P := by
    have hx : (fun x => (-intensity*ρ-x) * below 0 x) =
        (Iio 0).indicator (fun x => -intensity*ρ + -x) := by
      funext x
      by_cases hx : x < 0 <;> simp [below_formula, hx, sub_eq_add_neg]
    rw [hx, integral_indicator measurableSet_Iio, integral_add (integrable_const _)
      (show Integrable (fun x => -x) ((P:Measure ℝ).restrict (Iio 0)) from h.law.exp.first.neg.integrableOn), setIntegral_const, smul_eq_mul, mul_comm]
    rfl
  rw [response, h1] at he
  have h2 : intensity * ρ ^ 2 * (gain P (-ρ) / -ρ) = -intensity*ρ * gain P (-ρ) := by
    have := h.pos
    field_simp
  linarith only [he,h2]

theorem Contact.mean_identity {m : Minimizer} (c : Contact m) :
    (∫ x in Iio 0, -x ∂(dilate m.P c.ρ : Measure ℝ)) = failure m.P *
      ((c.R : Measure ℝ).real univ + intensity*c.ρ*(1 + positiveWindow m.P c.ρ c.ρ)) := by
  change negativeFirst c.Y = _
  rw [c.stationary.mean_identity, c.fail_eq]
  have he := c.external_window
  rw [c.fail_eq] at he
  linarith only [congrArg (fun z => intensity * c.ρ * z) he]

end

end LargeKT.Canonical

