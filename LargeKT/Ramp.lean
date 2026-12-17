module

public import LargeKT.ScaledContact

/-! One-sided linear ramps used to pass to a strict indicator in the covariance identity. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def ramp (a ε x : ℝ) := (shortfall (a+ε) x - shortfall a x) / ε
def band (a ε x : ℝ) := (below (a+ε) x - below a x) / ε

theorem ramp_primitive (a ε : ℝ) : Primitive (ramp a ε) (band a ε) := by
  intro x z
  have hint (b : ℝ) : Integrable (fun u => below b (x+u*z)) segment :=
    Integrable.of_bound ((below_measurable _).comp (by fun_prop)).aestronglyMeasurable 1
      (Eventually.of_forall fun u => by
        rw [Real.norm_eq_abs, abs_of_nonneg (below_nonneg ..)]
        exact below_le ..)
  unfold linearAverage band ramp
  rw [integral_div, integral_sub (hint _) (hint _), ← mul_div_assoc, mul_sub]
  change (z * linearAverage (below (a+ε)) x z - z * linearAverage (below a) x z) / ε = _
  rw [shortfall_primitive (a+ε), shortfall_primitive a]
  ring

variable {a ε x z : ℝ}

theorem ramp_measurable (a ε : ℝ) : Measurable (ramp a ε) :=
  ((shortfall_cont _).measurable.sub (shortfall_cont _).measurable).div_const ε

theorem band_measurable (a ε : ℝ) : Measurable (band a ε) :=
  ((below_measurable _).sub (below_measurable _)).div_const ε

theorem band_nonneg (he : 0 < ε) (a x : ℝ) : 0 ≤ band a ε x := by
  unfold band
  refine div_nonneg (sub_nonneg.mpr ?_) he.le
  simp only [below_formula]
  split_ifs <;> linarith

theorem band_int (a ε : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (band a ε) μ := ((below_int _ _).sub (below_int _ _)).div_const ε

theorem ramp_bounds (he : 0 < ε) (a x : ℝ) :
    below a x ≤ ramp a ε x ∧ ramp a ε x ≤ below (a+ε) x := by
  unfold ramp shortfall
  simp only [below_formula]
  rw [le_div_iff₀ he, div_le_iff₀ he]
  split_ifs <;> constructor <;> linarith

theorem ramp_norm (he : 0 < ε) (a x : ℝ) : ‖ramp a ε x‖ ≤ 1 := by
  have h := ramp_bounds he a x
  rw [Real.norm_eq_abs, abs_of_nonneg ((below_nonneg ..).trans h.1)]
  exact h.2.trans (below_le ..)

theorem linAvg_zero (g : ℝ → ℝ) (x : ℝ) : linearAverage g x 0 = g x := by
  simp [linearAverage]

theorem jumpAverage_nonneg {g : ℝ → ℝ} (P : ProbabilityMeasure ℝ) (hg : ∀ x, 0 ≤ g x) (z : ℝ) :
    0 ≤ jumpAverage P g z := integral_nonneg fun _ => integral_nonneg fun _ => hg _

theorem linearAverage_le {g : ℝ → ℝ} (x z C : ℝ)
    (hg : ∀ u ∈ Icc (0:ℝ) 1, g (x+u*z) ≤ C) (hi : Integrable (fun u => g (x+u*z)) segment) :
    linearAverage g x z ≤ C := by
  have h := integral_mono_ae hi (integrable_const C)
    ((ae_restrict_mem (μ := volume) measurableSet_Icc).mono fun u hu => hg u hu)
  simpa [linearAverage] using h

private theorem shortfall_down (a x : ℝ) (hz : 0 ≤ z) :
    shortfall a x - shortfall a (x+z) ≤ z ∧ shortfall a (x+z) ≤ shortfall a x := by
  simp only [shortfall, below_formula]
  split_ifs <;> constructor <;> linarith

/-- The left ramp is supported on the negative side, with derivative bounded by `1/ε`. -/
private theorem ramp_step (he : 0 < ε) (hz : 0 ≤ z) (x : ℝ) :
    (z+ε) * (ramp (-ε) ε x - ramp (-ε) ε (x+z)) ≤
      2*z * (below 0 x - below 0 (x+z+ε)) := by
  have h₁ := ramp_bounds he (-ε) x
  have h₂ := ramp_bounds he (-ε) (x+z)
  rw [neg_add_cancel] at h₁ h₂
  have hle : ramp (-ε) ε x - ramp (-ε) ε (x+z) ≤ 1 := by
    linarith [below_le 0 x, below_nonneg (-ε) (x+z)]
  have hdiff : ε * (ramp (-ε) ε x - ramp (-ε) ε (x+z)) ≤ z := by
    rw [ramp, ramp, mul_sub, mul_div_cancel₀ _ he.ne', mul_div_cancel₀ _ he.ne', neg_add_cancel]
    linarith only [(shortfall_down 0 x hz).1, (shortfall_down (-ε) x hz).2]
  by_cases h : x < 0 ∧ ¬ x+z+ε < 0
  · rw [below_formula, below_formula, ite_eq_left h.1, ite_eq_right h.2]
    linarith only [hdiff, mul_le_mul_of_nonneg_left hle hz]
  have heq : below 0 x = below 0 (x+z+ε) := by
    rw [below_formula,below_formula]
    split_ifs <;> simp_all; linarith
  rw [← heq, sub_self, mul_zero]
  apply mul_nonpos_of_nonneg_of_nonpos (by linarith)
  rw [sub_nonpos]
  by_cases hx : x < 0
  · have hh : x+z < -ε := by
      have ht := not_not.mp (fun h' => h ⟨hx,h'⟩)
      linarith
    exact h₁.2.trans ((by simp [below_formula,hx,hh] : below 0 x ≤ below (-ε) (x+z)).trans h₂.1)
  · exact h₁.2.trans (by rw [below_formula,ite_eq_right hx]; exact (below_nonneg ..).trans h₂.1)


variable {P : ProbabilityMeasure ℝ} {ρ : ℝ} {R : VarianceMeasure}

theorem band_at_zero (P : ProbabilityMeasure ℝ) (a ε : ℝ) :
    jumpAverage P (band a ε) 0 = (gain P (-a) - gain P (-(a+ε))) / ε := by
  rw [jumpAverage_zero]
  unfold band
  rw [integral_div, integral_sub (below_int ..) (below_int ..), below_average, below_average,
    gain, gain, neg_neg, neg_neg]
  ring

@[simp] theorem gain_zero (P : ProbabilityMeasure ℝ) : gain P 0 = 0 := by
  simp [gain,failure]

private theorem ramp_shift (P : ProbabilityMeasure ℝ) (he : 0 < ε) (d : ℝ) :
    Integrable (fun x => ramp (-ε) ε (x+d)) (P : Measure ℝ) :=
  Integrable.of_bound ((ramp_measurable ..).comp (by fun_prop)).aestronglyMeasurable 1
    (Eventually.of_forall fun _ => ramp_norm he _ _)

private theorem ramp_difference (P : ProbabilityMeasure ℝ) (he : 0 < ε) {u v : ℝ} (huv : u ≤ v) :
    (v-u+ε) * ((∫ x, ramp (-ε) ε (x+u) ∂(P : Measure ℝ)) -
      ∫ x, ramp (-ε) ε (x+v) ∂(P : Measure ℝ)) ≤
      2*(v-u) * (gain P (v+ε) - gain P u) := by
  have hi (a : ℝ) : Integrable (fun x => below 0 (x+a)) (P : Measure ℝ) :=
    Integrable.of_bound ((below_measurable _).comp (by fun_prop)).aestronglyMeasurable 1
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (below_nonneg ..)]; exact below_le ..)
  have h1 : Integrable (fun x => ramp (-ε) ε (x+u) - ramp (-ε) ε (x+v)) (P:Measure ℝ) :=
    (ramp_shift P he u).sub (ramp_shift P he v)
  have h2 : Integrable (fun x => below 0 (x+u) - below 0 (x+(v+ε))) (P:Measure ℝ) :=
    (hi u).sub (hi (v+ε))
  have hh := integral_mono (h1.const_mul (v-u+ε)) (h2.const_mul (2*(v-u))) (fun x => by
    have h := ramp_step he (sub_nonneg.mpr huv) (x+u)
    rwa [add_add_sub_cancel, add_assoc x v] at h)
  rw [integral_const_mul, integral_const_mul, integral_sub (ramp_shift P he u) (ramp_shift P he v),
    integral_sub (hi _) (hi _), below_shift_integral, below_shift_integral,
    zero_sub, zero_sub] at hh
  unfold gain
  linarith only [hh]

theorem Stationary.band_upper (h : Stationary P R ρ) (he : 0 < ε) :
    ∀ᵐ z ∂(R : Measure ℝ), jumpAverage P (band (-ε) ε) z ≤ 2 * failure P := by
  have hg (x : ℝ) (hx : 0 < x) := h.all x (by linarith [h.pos])
  have hz := h.fail
  filter_upwards [h.actual] with z hcontact
  have hid := (ramp_primitive (-ε) ε).avg P z
  rw [integral_sub (show Integrable (ramp (-ε) ε) (P:Measure ℝ) by
    simpa using ramp_shift P he 0) (ramp_shift P he z)] at hid
  rcases lt_trichotomy 0 z with hp | hp | hp
  · have hstep := ramp_difference P he hp.le
    simp only [add_zero,sub_zero, gain_zero,← hid] at hstep
    apply le_of_mul_le_mul_left _ hp
    apply le_of_mul_le_mul_left _ (add_pos hp he)
    linarith only [hstep,mul_le_mul_of_nonneg_left (hg _ (add_pos hp he)) hp.le]
  · subst z
    rw [band_at_zero, neg_neg, neg_add_cancel, neg_zero, gain_zero, sub_zero, div_le_iff₀ he]
    linarith [hg ε he, mul_pos hz he]
  · have hstep := ramp_difference P he hp.le
    simp only [add_zero,zero_sub,zero_add] at hstep
    rw [← neg_sub, ← hid] at hstep
    apply le_of_mul_le_mul_left _ (neg_pos.mpr hp)
    apply le_of_mul_le_mul_left _ (add_pos (neg_pos.mpr hp) he)
    linarith only [hstep, mul_le_mul_of_nonneg_left
      (sub_le_sub (hg ε he) hcontact.2.2.ge) (neg_nonneg.mpr hp.le)]

theorem Stationary.left_origin (h : Stationary P R ρ) (he : 0 < ε) :
    jumpAverage P (band (-ε) ε) 0 ≤ failure P := by
  rw [band_at_zero,neg_neg,neg_add_cancel,neg_zero,gain_zero,sub_zero,div_le_iff₀ he]
  exact h.all ε (by linarith [h.pos])

theorem Stationary.right_origin (h : Stationary P R ρ) (he : 0 < ε) (he' : ε ≤ ρ) :
    failure P ≤ jumpAverage P (band 0 ε) 0 := by
  rw [band_at_zero,neg_zero,zero_add,gain_zero,le_div_iff₀ he]
  linarith only [h.all (-ε) (neg_le_neg he')]

theorem ramp_left_limit (x : ℝ) :
    Tendsto (fun ε => ramp (-ε) ε x) (𝓝[>] 0) (𝓝 (below 0 x)) := by
  refine tendsto_const_nhds.congr' ?_
  by_cases h : x < 0
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (neg_pos.mpr h)).filter_mono nhdsWithin_le_nhds] with ε he hε
    have ha := ramp_bounds he (-ε) x
    have hx : x < -ε := by linarith
    rw [neg_add_cancel] at ha
    exact le_antisymm ((by simp [below_formula,h,hx] : below 0 x ≤ below (-ε) x).trans ha.1) ha.2
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have ha := ramp_bounds he (-ε) x
    rw [neg_add_cancel] at ha
    have hh : below 0 x ≤ below (-ε) x := by rw [below_formula,ite_eq_right h]; exact below_nonneg ..
    exact le_antisymm (hh.trans ha.1) ha.2

theorem ramp_right_limit {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun ε => ramp 0 ε x) (𝓝[>] 0) (𝓝 (below 0 x)) := by
  refine tendsto_const_nhds.congr' ?_
  rcases lt_or_gt_of_ne hx with h | h
  · filter_upwards [self_mem_nhdsWithin] with ε he
    have ha := ramp_bounds he 0 x
    exact le_antisymm ha.1 (ha.2.trans (by rw [below_formula 0,ite_eq_left h]; exact below_le ..))
  · filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds] with ε he hε
    have ha := ramp_bounds he 0 x
    have hh : below (0+ε) x ≤ below 0 x := by
      rw [zero_add,below_formula,ite_eq_right (not_lt.mpr hε.le)]
      exact below_nonneg ..
    exact le_antisymm ha.1 (ha.2.trans hh)


def Approximates (P : ProbabilityMeasure ℝ) (a : ℝ → ℝ) : Prop :=
  ∀ z, ∀ᵐ x ∂(P : Measure ℝ),
    Tendsto (fun ε => ramp (a ε) ε (x+z)) (𝓝[>] 0) (𝓝 (below 0 (x+z)))

theorem left_approximates (P : ProbabilityMeasure ℝ) : Approximates P (fun ε => -ε) :=
  fun _ => Eventually.of_forall fun _ => ramp_left_limit _

theorem right_approximates {P : ProbabilityMeasure ℝ}
    (hn : ∀ x, (P : Measure ℝ) {x} = 0) : Approximates P (fun _ => 0) := by
  intro z
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (hn (-z))] with x hx
  exact ramp_right_limit (by intro h; exact hx (show x = -z by linarith))

variable {a₀ : ℝ → ℝ}

theorem Approximates.mean (ha : Approximates P a₀) (z : ℝ) :
    Tendsto (fun ε => ∫ x, ramp (a₀ ε) ε (x+z) ∂(P : Measure ℝ)) (𝓝[>] 0)
      (𝓝 ((P : Measure ℝ).real (Iio (-z)))) := by
  have hv := below_shift_integral P z 0
  rw [zero_sub] at hv
  rw [← hv]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    (Eventually.of_forall fun ε => ((ramp_measurable ..).comp (by fun_prop)).aestronglyMeasurable)
    ?_ (integrable_const _) (ha z)
  filter_upwards [self_mem_nhdsWithin] with ε he
  exact Eventually.of_forall fun _ => ramp_norm he _ _

theorem Approximates.jump (ha : Approximates P a₀) (hz : z ≠ 0) :
    Tendsto (fun ε => jumpAverage P (band (a₀ ε) ε) z) (𝓝[>] 0)
      (𝓝 (gain P z / z)) := by
  have h := ((ha.mean 0).sub (ha.mean z)).div_const z
  rw [neg_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε he
  have hint (d : ℝ) : Integrable (fun x => ramp (a₀ ε) ε (x+d)) (P:Measure ℝ) :=
    Integrable.of_bound ((ramp_measurable ..).comp (by fun_prop)).aestronglyMeasurable 1
      (Eventually.of_forall fun _ => ramp_norm he _ _)
  rw [div_eq_iff hz, mul_comm, (ramp_primitive _ ε).avg P z,
    integral_sub (show Integrable (ramp (a₀ ε) ε) (P:Measure ℝ) by simpa using hint 0) (hint z)]
  simp only [add_zero]

theorem Approximates.centered (ha : Approximates P a₀) (hP : Exponential P) (m : ℝ) :
    Tendsto (fun ε => ∫ x, (m-x) * ramp (a₀ ε) ε x ∂(P : Measure ℝ)) (𝓝[>] 0)
      (𝓝 (∫ x, (m-x) * below 0 x ∂(P : Measure ℝ))) := by
  have hm : Integrable (fun x => m-x) (P:Measure ℝ) := (integrable_const _).sub hP.first
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖m-x‖)
    (Eventually.of_forall fun ε => (Measurable.mul (by fun_prop) (ramp_measurable ..)).aestronglyMeasurable)
    ?_ hm.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with ε he
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ramp_norm he _ _)
  · filter_upwards [ha 0] with x hx
    simpa only [add_zero] using hx.const_mul (m-x)

theorem stationary_integrable (_h : Stationary P R ρ) {g : ℝ → ℝ}
    (hi : Integrable g (jumpSpread P (R + externalVar ρ))) :
    Integrable (jumpAverage P g) (R:Measure ℝ) := by
  have hh := jumpAverage_integrable hi
  rw [FiniteMeasure.toMeasure_add] at hh
  exact hh.left_of_add_measure

theorem Stationary.split (h : Stationary P R ρ) {f g : ℝ → ℝ}
    (hfg : Primitive f g) (hg : Measurable g)
    (hi : Integrable g (jumpSpread P (R + externalVar ρ)))
    (hf : Integrable (fun x => (-Barrier.intensity*ρ-x)*f x) (P:Measure ℝ)) :
    (∫ x, (-Barrier.intensity*ρ-x)*f x ∂(P:Measure ℝ)) =
      (∫ z, jumpAverage P g z ∂(R:Measure ℝ)) + Barrier.intensity*ρ^2*jumpAverage P g (-ρ) := by
  have he := jumpAverage_integrable hi
  rw [FiniteMeasure.toMeasure_add] at he
  rw [h.law.parts hfg hg hi hf, FiniteMeasure.toMeasure_add,
    integral_add_measure he.left_of_add_measure he.right_of_add_measure,
    externalVar, FiniteMeasure.toMeasure_smul, externalAtom, FiniteMeasure.toMeasure_mk,
    integral_smul_nnreal_measure, integral_dirac, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (mul_nonneg Barrier.intensity_pos.le (sq_nonneg _))]

theorem Stationary.no_atoms (h : Stationary P R ρ) (hR : (R:Measure ℝ) {0} ≠ 0) (x : ℝ) :
    (P:Measure ℝ) {x} = 0 := by
  let g := ({x} : Set ℝ).indicator (1 : ℝ → ℝ)
  have hg : Measurable g := measurable_one.indicator (measurableSet_singleton _)
  have hi : Integrable g (jumpSpread P (R+externalVar ρ)) :=
    (integrable_const _).indicator (measurableSet_singleton _)
  have hp : Primitive (fun _ => 0) g := by
    intro y z
    rw [segment_interval, sub_self]
    have h0 : g =ᵐ[volume] fun _ => 0 :=
      (measure_eq_zero_iff_ae_notMem.mp (measure_singleton x (μ := volume))).mono
        (fun _ ht => indicator_of_notMem ht _)
    exact (intervalIntegral.integral_congr_ae (h0.mono fun _ he _ => he)).trans (by simp)
  have hh := h.law.parts hp hg hi (by simp)
  simp only [mul_zero,integral_zero] at hh
  have hg0 : ∀ y, 0 ≤ g y := fun y => by by_cases hy : y = x <;> simp [g,hy]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall
    (jumpAverage_nonneg P hg0)) (jumpAverage_integrable hi)).mp hh.symm
  have hze : jumpAverage P g 0 = 0 := by
    by_contra hz
    apply hR
    change ∀ᵐ z ∂(↑(R + externalVar ρ) : Measure ℝ), jumpAverage P g z = 0 at h0
    rw [ae_iff] at h0
    have hsub : ({0} : Set ℝ) ⊆ {z | ¬jumpAverage P g z = 0} := singleton_subset_iff.mpr hz
    rw [FiniteMeasure.toMeasure_add, add_apply, add_eq_zero] at h0
    exact measure_mono_null hsub h0.1
  rw [jumpAverage_zero, show g = _ from rfl, integral_indicator_one (measurableSet_singleton _)] at hze
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hze

end

end LargeKT.Canonical

