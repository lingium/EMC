module

public import LargeKT.ContactMean

/-! Exponential tests on both sides of the threshold. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set

namespace LargeKT.Canonical

noncomputable section

open Barrier

def lap (μ : Measure ℝ) (s : ℝ) := ∫ x, Real.exp (-s*x) ∂μ

def lapDeriv (μ : Measure ℝ) (s : ℝ) := ∫ x, -x * Real.exp (-s*x) ∂μ

def strictPart (P : ProbabilityMeasure ℝ) := (P : Measure ℝ).restrict (Iio 0)

def expFlux (P : ProbabilityMeasure ℝ) (s z : ℝ) :=
  jumpAverage P (fun x => s * tiltBelow s x) z

variable {P : ProbabilityMeasure ℝ} {ρ s z : ℝ} {R : VarianceMeasure}

theorem lap_deriv {μ : Measure ℝ} (h : ∀ t : ℝ, Integrable (fun x => Real.exp (t*x)) μ)
    (s : ℝ) : HasDerivAt (lap μ) (lapDeriv μ s) s := by
  have he : integrableExpSet (fun x : ℝ => -x) μ = univ := by
    refine eq_univ_of_forall fun t => ?_
    change Integrable (fun x : ℝ => Real.exp (t * -x)) μ
    simpa only [neg_mul,mul_neg] using h (-t)
  have hd := hasDerivAt_mgf (show s ∈ interior (integrableExpSet (fun x : ℝ => -x) μ) by
    rw [he,interior_univ]; exact mem_univ _)
  unfold lap lapDeriv
  unfold mgf at hd
  simpa only [neg_mul, mul_neg] using hd

theorem lap_pos (h : Exponential P) (s : ℝ) : 0 < lap (P:Measure ℝ) s :=
  (mgf_pos_iff (X := id) (μ := (P:Measure ℝ)) (t := -s)).mpr (h _)

theorem exp_int (h : Exponential P) (s z : ℝ) :
    Integrable (fun x => Real.exp (-s*(x+z))) (P : Measure ℝ) := by
  simp only [mul_add, Real.exp_add]
  exact (h (-s)).mul_const _

theorem short_int (h : Exponential P) (s z : ℝ) :
    Integrable (fun x => shortExp s (x+z)) (P : Measure ℝ) := by
  have he : (fun x => shortExp s (x+z)) =
      (Iio (-z)).indicator (fun x => Real.exp (-s*(x+z))-1) := by
    funext x
    have h' : x+z < 0 ↔ x < -z := by constructor <;> intro h <;> linarith
    by_cases hx : x < -z <;> simp [shortExp,below_formula,h',hx]
  rw [he]
  exact ((exp_int h s z).sub (integrable_const _)).indicator measurableSet_Iio

theorem tilt_formula (s : ℝ) : tiltBelow s = (Iio 0).indicator (fun x => Real.exp (-s*x)) := by
  funext x
  by_cases hx : x < 0 <;> simp [tiltBelow,below_formula,hx]

theorem avg_full (h : Exponential P) (s z : ℝ) :
    jumpAverage P (fun x => s * Real.exp (-s*x)) z =
      jumpSlope z s * lap (P : Measure ℝ) s := by
  by_cases hz : z = 0
  · rw [hz, jumpAverage_zero, integral_const_mul, jumpSlope, ite_eq_left rfl]
    rfl
  apply mul_left_cancel₀ hz
  rw [(fullExp_primitive s).avg P z, jumpSlope, ite_eq_right hz,
    ← mul_assoc, mul_div_cancel₀ _ hz, lap, integral_sub (h _) (exp_int h s z)]
  simp_rw [mul_add,Real.exp_add]
  rw [integral_mul_const]
  ring

private theorem step_up (hs : 0 ≤ s) (hz : 0 < z) (x : ℝ) :
    shortExp s x - shortExp s (x+z) ≤ (1-Real.exp (-s*z)) * tiltBelow s x := by
  have he : Real.exp (-s*(x+z)) = Real.exp (-s*x) * Real.exp (-s*z) := by
    rw [mul_add, Real.exp_add]
  simp only [shortExp,tiltBelow,below_formula]
  split_ifs with h1 h2
  · linarith
  · linarith [Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (not_lt.mp h2))]
  · linarith
  · simp

private theorem step_down (hs : 0 ≤ s) (hz : z < 0) (x : ℝ) :
    (1-Real.exp (-s*z)) * (tiltBelow s x + (below 0 (x+z) - below 0 x)) ≤
      shortExp s x - shortExp s (x+z) := by
  have he : Real.exp (-s*(x+z)) = Real.exp (-s*x) * Real.exp (-s*z) := by
    rw [mul_add, Real.exp_add]
  simp only [shortExp,tiltBelow,below_formula]
  split_ifs with h1 h2
  · linarith
  · linarith
  · linarith [Real.exp_le_exp.mpr (show -s*(x+z) ≤ -s*z by nlinarith)]
  · simp

theorem flux_positive_shift (h : Exponential P) (hs : 0 ≤ s) (hz : 0 ≤ z) :
    expFlux P s z ≤ jumpSlope z s * lap (strictPart P) s := by
  have ht : Integrable (tiltBelow s) (P : Measure ℝ) := by
    rw [tilt_formula]
    exact (h _).indicator measurableSet_Iio
  have he : (∫ x, tiltBelow s x ∂(P:Measure ℝ)) = lap (strictPart P) s := by
    rw [tilt_formula,integral_indicator measurableSet_Iio]
    rfl
  rcases hz.eq_or_lt with rfl | hp
  · rw [expFlux,jumpAverage_zero,integral_const_mul,he,jumpSlope,ite_eq_left rfl]
  have hi : Integrable (fun x => shortExp s x - shortExp s (x+z)) (P:Measure ℝ) :=
    (show Integrable (shortExp s) (P:Measure ℝ) by simpa using short_int h s 0).sub (short_int h s z)
  have hb := integral_mono hi (ht.const_mul (1-Real.exp (-s*z))) (step_up hs hp)
  rw [integral_const_mul,he,← (shortExp_primitive s).avg P z] at hb
  rw [jumpSlope,ite_eq_right hp.ne',div_mul_eq_mul_div, le_div_iff₀ hp, mul_comm]
  exact hb

theorem flux_negative_shift (h : Exponential P) (hs : 0 ≤ s) (hz : z < 0) :
    expFlux P s z ≤ jumpSlope z s * (lap (strictPart P) s - gain P z) := by
  have ht : Integrable (tiltBelow s) (P : Measure ℝ) := by
    rw [tilt_formula]
    exact (h _).indicator measurableSet_Iio
  have he : (∫ x, tiltBelow s x ∂(P:Measure ℝ)) = lap (strictPart P) s := by
    rw [tilt_formula,integral_indicator measurableSet_Iio]
    rfl
  have hd : Integrable (fun x => below 0 (x+z)) (P:Measure ℝ) := by
    have h' : (fun x => below 0 (x+z)) = below (-z) := by
      funext x
      simp only [below_formula,show x+z < 0 ↔ x < -z by constructor <;> intro h <;> linarith]
    rw [h']
    exact below_int ..
  have hi : Integrable (fun x => shortExp s x - shortExp s (x+z)) (P:Measure ℝ) :=
    (show Integrable (shortExp s) (P:Measure ℝ) by simpa using short_int h s 0).sub (short_int h s z)
  have hd' : Integrable (fun x => below 0 (x+z) - below 0 x) (P:Measure ℝ) := hd.sub (below_int ..)
  have hf : Integrable (fun x => tiltBelow s x + (below 0 (x+z) - below 0 x)) (P:Measure ℝ) := ht.add hd'
  have hb := integral_mono (hf.const_mul (1-Real.exp (-s*z))) hi (step_down hs hz)
  rw [integral_const_mul, integral_add ht hd', integral_sub hd (below_int ..), he,
    below_shift_integral,zero_sub,below_average, ← (shortExp_primitive s).avg P z] at hb
  rw [jumpSlope,ite_eq_right hz.ne,div_mul_eq_mul_div, le_div_iff_of_neg hz, mul_comm (expFlux ..)]
  unfold gain failure expFlux
  linarith only [hb]


def internalSlope (R : VarianceMeasure) (s : ℝ) := ∫ z, jumpSlope z s ∂(R : Measure ℝ)
def totalSlope (R : VarianceMeasure) (ρ s : ℝ) :=
  internalSlope R s + intensity * ρ * Real.exp (ρ*s)

private theorem weighted_exp (h : Exponential P) (m s : ℝ) :
    Integrable (fun x => (m-x) * Real.exp (-s*x)) (P:Measure ℝ) := by
  simp only [sub_mul]
  exact ((h (-s)).const_mul _).sub (h.expFirst (-s))

private theorem weighted_lap {μ : Measure ℝ}
    (h1 : Integrable (fun x => Real.exp (-s*x)) μ)
    (h2 : Integrable (fun x => x*Real.exp (-s*x)) μ) (m : ℝ) :
    (∫ x, (m-x)*Real.exp (-s*x) ∂μ) = m * lap μ s + lapDeriv μ s := by
  simp only [sub_mul, lap, lapDeriv]
  rw [integral_sub (h1.const_mul _) h2, integral_const_mul, sub_eq_add_neg]
  simp only [neg_mul,integral_neg]

theorem Stationary.slope_integrable (h : Stationary P R ρ) (s : ℝ) :
    Integrable (fun z => jumpSlope z s) (R:Measure ℝ) := by
  have hi := stationary_integrable h ((h.law.spread_exp (-s)).const_mul s)
  have hm := hi.div_const (lap (P:Measure ℝ) s)
  simp_rw [avg_full h.law.exp, mul_div_cancel_right₀ _ (lap_pos h.law.exp _).ne'] at hm
  exact hm

theorem external_slope (hρ : 0 < ρ) (s : ℝ) :
    ρ * jumpSlope (-ρ) s = Real.exp (ρ*s) - 1 := by
  rw [jumpSlope, ite_eq_right (neg_ne_zero.mpr hρ.ne'), neg_mul_neg, mul_comm s]
  field_simp
  ring

theorem Stationary.lap_identity (h : Stationary P R ρ) (s : ℝ) :
    lapDeriv (P:Measure ℝ) s = totalSlope R ρ s * lap (P:Measure ℝ) s := by
  have hh := h.split (fullExp_primitive s) (by fun_prop)
    ((h.law.spread_exp (-s)).const_mul s) (weighted_exp h.law.exp _ s)
  simp_rw [avg_full h.law.exp] at hh
  rw [weighted_lap (h.law.exp _) (h.law.exp.expFirst _), integral_mul_const] at hh
  unfold totalSlope internalSlope
  linarith only [hh,congrArg (fun x => intensity * ρ * x * lap (P:Measure ℝ) s)
    (external_slope h.pos s)]

theorem Stationary.log_derivative (h : Stationary P R ρ) (s : ℝ) :
    HasDerivAt (fun x => Real.log (lap (P:Measure ℝ) x)) (totalSlope R ρ s) s := by
  have hx := (lap_deriv h.law.exp s).log (lap_pos h.law.exp _).ne'
  rwa [h.lap_identity, mul_div_cancel_right₀ _ (lap_pos h.law.exp _).ne'] at hx

private theorem truncated_integrable (h : Stationary P R ρ) (s : ℝ) :
    Integrable (fun x => s * tiltBelow s x) (jumpSpread P (R + externalVar ρ)) := by
  rw [tilt_formula]
  exact ((h.law.spread_exp (-s)).indicator measurableSet_Iio).const_mul _

theorem Stationary.flux_integrable (h : Stationary P R ρ) (s : ℝ) :
    Integrable (expFlux P s) (R:Measure ℝ) :=
  stationary_integrable h (truncated_integrable h s)

theorem Stationary.short_identity (h : Stationary P R ρ) (s : ℝ) :
    lapDeriv (strictPart P) s - intensity*ρ * lap (strictPart P) s -
      ((R:Measure ℝ).real univ * failure P - intensity*ρ * gain P (-ρ)) =
      (∫ z, expFlux P s z ∂(R:Measure ℝ)) + intensity*ρ^2*expFlux P s (-ρ) := by
  let m := -intensity*ρ
  have hm : Integrable (fun x => m-x) (P:Measure ℝ) :=
    (integrable_const _).sub h.law.exp.first
  have hfun : (fun x => (m-x) * shortExp s x) =
      (Iio 0).indicator (fun x => (m-x) * Real.exp (-s*x) - (m-x)) := by
    funext x
    by_cases hx : x < 0 <;> simp [shortExp,below_formula,hx]; ring
  have hi : Integrable (fun x => (m-x) * shortExp s x) (P:Measure ℝ) := by
    rw [hfun]
    exact ((weighted_exp h.law.exp _ s).sub hm).indicator measurableSet_Iio
  have hg : Measurable (fun x => s * tiltBelow s x) := by
    rw [tilt_formula]
    exact measurable_const.mul ((by fun_prop : Measurable (fun x : ℝ => Real.exp (-s*x))).indicator
      measurableSet_Iio)
  have hh := h.split (shortExp_primitive s) hg (truncated_integrable h s) hi
  change (∫ x, (m-x)*shortExp s x ∂(P:Measure ℝ)) = _ at hh
  unfold expFlux
  rw [← hh, hfun, integral_indicator measurableSet_Iio, integral_sub
    (weighted_exp h.law.exp m s).integrableOn hm.integrableOn,
    weighted_lap (h.law.exp _).integrableOn (h.law.exp.expFirst _).integrableOn]
  have hr : (∫ x in Iio 0, m-x ∂(P:Measure ℝ)) =
      (R:Measure ℝ).real univ * failure P - intensity*ρ*gain P (-ρ) := by
    have hr := le_antisymm (response_upper h) (response_lower h)
    have hid : (fun x => (m-x)*below 0 x) = (Iio 0).indicator (fun x => m-x) := by
      funext x
      by_cases hx : x < 0 <;> simp [below_formula,hx]
    rw [response,hid,integral_indicator measurableSet_Iio] at hr
    have hmul : intensity*ρ^2*(gain P (-ρ) / (-ρ)) = -intensity*ρ * gain P (-ρ) := by
      have := h.pos
      field_simp
    linarith only [hr,hmul]
  rw [hr]
  unfold strictPart m
  ring

end

end LargeKT.Canonical

