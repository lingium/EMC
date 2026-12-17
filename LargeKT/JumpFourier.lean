module

public import LargeKT.BoundedMoments
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion

/-! Derivatives of characteristic functions for bounded Lévy jumps. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace LargeKT.Canonical

noncomputable section

def segment : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure segment := by
  constructor
  rw [segment, Measure.restrict_apply_univ, Real.volume_Icc]
  norm_num

def wave (t x : ℝ) := Complex.exp ((x : ℂ)*t*Complex.I)

theorem wave_char (μ : Measure ℝ) (t : ℝ) :
    charFun μ t = ∫ x, wave t x ∂μ := by
  simp only [charFun_apply, Real.inner_apply, Complex.ofReal_mul, wave]

@[simp] theorem wave_norm (t x : ℝ) : ‖wave t x‖ = 1 := by
  rw [wave, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]

theorem wave_int (t : ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (wave t) μ :=
  Integrable.of_bound (by unfold wave; fun_prop) 1 (Eventually.of_forall fun x => (wave_norm t x).le)

def avgWave (t z : ℝ) := ∫ u, wave t (u*z) ∂segment

theorem avgWave_continuous (t : ℝ) : Continuous (avgWave t) :=
  continuous_parametric_integral_of_continuous (f := fun z u => wave t (u*z))
    (by unfold Function.uncurry wave; fun_prop) isCompact_Icc

theorem avgWave_bound (t z : ℝ) : ‖avgWave t z‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le_const (μ := segment)
    (f := fun u => wave t (u*z)) (Eventually.of_forall fun _ => (wave_norm _ _).le)
  rwa [probReal_univ, mul_one] at h

theorem avgWave_eq (t z : ℝ) :
    (z : ℂ)*t*Complex.I * avgWave t z = wave t z - 1 := by
  have hd (x : ℝ) : HasDerivAt (fun u => wave t (u*z))
      ((z : ℂ)*t*Complex.I * wave t (x*z)) x := by
    unfold wave
    convert ((((hasDerivAt_id' x).mul_const z).ofReal_comp.mul_const (t:ℂ)).mul_const
      Complex.I).cexp using 1
    push_cast
    ring
  have hc : Continuous (fun u => (z : ℂ)*t*Complex.I * wave t (u*z)) := by unfold wave; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (hc.intervalIntegrable (0:ℝ) 1)
  rw [intervalIntegral.integral_of_le zero_le_one, one_mul, zero_mul, ← integral_Icc_eq_integral_Ioc,
    integral_const_mul, show wave t 0 = 1 by simp [wave]] at he
  exact he

def weight (y : Coord) := max 1 |physical y|

theorem weight_measurable : Measurable weight := by
  have h := measurable_physical
  unfold weight
  fun_prop

theorem kernel_deriv (t : ℝ) {y : Coord} (hy : |y.val| < 1) :
    HasDerivAt (fun u => exponentKernel u y)
      ((weight y : ℂ) * (-(t:ℂ) * avgWave t (physical y))) t := by
  let x := physical y
  have he (u : ℝ) : (jumpEnergy x : ℂ) * exponentKernel u y = raw u x :=
    physical_kernel u y
  by_cases hx : x = 0
  · have hz : physical y = 0 := hx
    have hy0 : y = coord 0 := (physical_coord hy).symm.trans (congrArg coord hz)
    rw [weight, hz, show avgWave t 0 = 1 by simp [avgWave,wave]]
    simp only [abs_zero, max_eq_left zero_le_one, Complex.ofReal_one, one_mul, hy0, kernel_gaussian]
    have hid := (hasDerivAt_id' t).ofReal_comp
    simp only [sq]
    convert (hid.mul hid).neg.div_const 2 using 1
    push_cast
    ring
  have hJ : (jumpEnergy x : ℂ) ≠ 0 := by
    exact_mod_cast (lt_min (sq_pos_of_ne_zero hx) (abs_pos.mpr hx)).ne'
  have hm : (jumpEnergy x : ℂ) * (weight y : ℂ) = (x : ℂ)^2 := by
    suffices jumpEnergy x * weight y = x ^ 2 by exact_mod_cast this
    change min (x^2) |x| * max 1 |x| = x^2
    rcases le_total |x| 1 with h | h
    · rw [max_eq_left h, mul_one, min_eq_left (by nlinarith [sq_abs x, abs_nonneg x])]
    · rw [max_eq_right h, min_eq_right (by nlinarith [sq_abs x])]
      exact (sq_abs x).symm ▸ (sq |x|).symm
  have he' : (fun u => exponentKernel u y) = fun u => raw u x / (jumpEnergy x : ℂ) := by
    funext u
    rw [← he, mul_div_cancel_left₀ _ hJ]
  rw [he']
  have hid := (((hasDerivAt_id' t).ofReal_comp.const_mul (x:ℂ)).mul_const Complex.I)
  unfold raw
  convert (((hid.cexp).sub_const 1).sub hid).div_const (jumpEnergy x : ℂ) using 1
  rw [eq_div_iff hJ]
  have hi := avgWave_eq t x
  unfold wave at hi
  change (weight y : ℂ) * (-(t:ℂ) * avgWave t x) * ↑(jumpEnergy x) = _
  push_cast
  rw [mul_comm, ← mul_assoc,hm]
  linear_combination (x:ℂ)*Complex.I * hi - (x:ℂ)^2*t*avgWave t x * Complex.I_sq

abbrev VarianceMeasure := FiniteMeasure ℝ

def varianceFourier (R : VarianceMeasure) (t : ℝ) :=
  ∫ z, avgWave t z ∂(R : Measure ℝ)

structure JumpLaw (P : ProbabilityMeasure ℝ) (m : ℝ) (R : VarianceMeasure) : Prop where
  exp : Exponential P
  bound : ∃ M : ℝ, ∀ᵐ z ∂(R : Measure ℝ), |z| ≤ M
  deriv : ∀ t, HasDerivAt (charFun (P : Measure ℝ))
    (charFun (P : Measure ℝ) t * ((m:ℂ)*Complex.I - (t:ℂ) * varianceFourier R t)) t


variable {η : EnergyMeasure} {P : ProbabilityMeasure ℝ} {M : ℝ}

theorem BoundedJumps.weight_integrable (h : BoundedJumps η M) :
    Integrable weight (η : Measure Coord) := by
  refine Integrable.of_bound weight_measurable.aestronglyMeasurable (max 1 M) ?_
  filter_upwards [h] with y hy
  rw [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (le_max_left ..) : 0 ≤ weight y)]
  exact max_le_max le_rfl hy.2

def varMeasure (h : BoundedJumps η M) : VarianceMeasure :=
  let μ := (η : Measure Coord).withDensity (fun y => ENNReal.ofReal (weight y))
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal h.weight_integrable.hasFiniteIntegral
  ⟨μ.map physical, inferInstance⟩

theorem ae_var (h : BoundedJumps η M) {p : ℝ → Prop} (hp : MeasurableSet {x | p x})
    (ha : ∀ᵐ y ∂(η : Measure Coord), p (physical y)) :
    ∀ᵐ x ∂(varMeasure h : Measure ℝ), p x := by
  unfold varMeasure
  dsimp only [FiniteMeasure.toMeasure_mk]
  rw [ae_map_iff measurable_physical.aemeasurable hp]
  exact ha.filter_mono (withDensity_absolutelyContinuous _ _).ae_le

theorem var_mass (h : BoundedJumps η M) : energy η ≤ (varMeasure h : Measure ℝ).real univ := by
  unfold varMeasure
  dsimp only [FiniteMeasure.toMeasure_mk]
  rw [Measure.real, Measure.map_apply measurable_physical MeasurableSet.univ, Set.preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal h.weight_integrable
      (Eventually.of_forall fun _ => zero_le_one.trans (le_max_left ..)),
    ENNReal.toReal_ofReal (integral_nonneg (f := weight) fun _ => zero_le_one.trans (le_max_left ..))]
  have hh := integral_mono (integrable_const 1) h.weight_integrable (fun _ => le_max_left ..)
  simpa [integral_const, energy_real] using hh

private theorem fourier_as_integral (h : BoundedJumps η M) (t : ℝ) :
    -(t:ℂ) * varianceFourier (varMeasure h) t =
      ∫ y, (weight y : ℂ)* (-(t:ℂ)*avgWave t (physical y)) ∂(η : Measure Coord) := by
  unfold varianceFourier varMeasure
  dsimp only [FiniteMeasure.toMeasure_mk]
  rw [integral_map measurable_physical.aemeasurable (avgWave_continuous t).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul weight_measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (show 0 ≤ weight y from zero_le_one.trans (le_max_left ..)),
    Complex.real_smul, mul_left_comm]

theorem logFourier_deriv (h : BoundedJumps η M) (t : ℝ) :
    HasDerivAt (logFourier η) (-(t:ℂ) * varianceFourier (varMeasure h) t) t := by
  rw [fourier_as_integral]
  let F := fun (s : ℝ) y => (weight y : ℂ) * (-(s:ℂ)*avgWave s (physical y))
  have hF : AEStronglyMeasurable (F t) (η : Measure Coord) :=
    (weight_measurable.complex_ofReal.mul
      ((measurable_const (a := -(t:ℂ))).mul ((avgWave_continuous t).measurable.comp measurable_physical))).aestronglyMeasurable
  have hs : Metric.ball t 1 ∈ 𝓝 t := Metric.ball_mem_nhds _ zero_lt_one
  have hbound : ∀ᵐ y ∂(η : Measure Coord), ∀ s ∈ Metric.ball t 1, ‖F s y‖ ≤ max 1 M * (|t|+1) := by
    filter_upwards [h] with y hy
    intro s hs
    have ht : |s| ≤ |t| + 1 := by
      rw [Metric.mem_ball, Real.dist_eq] at hs
      linarith [abs_sub_abs_le_abs_sub s t]
    rw [show F s y = _ from rfl, norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ weight y from
        zero_le_one.trans (le_max_left ..))]
    exact mul_le_mul (max_le_max le_rfl hy.2)
      ((mul_le_of_le_one_right (abs_nonneg s) (avgWave_bound ..)).trans ht)
      (by positivity) (by positivity)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := exponentKernel) (F' := F)
    hs (Eventually.of_forall fun u => (kernel_continuous u).aestronglyMeasurable)
    ((kernel_continuous t).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hF hbound (integrable_const _) (h.mono fun y hy s _ => kernel_deriv s hy.1)).2

theorem internal_jumpLaw (h : BoundedJumps η M) (hP : Law η 0 P) :
    JumpLaw P 0 (varMeasure h) := by
  have hM : 0 ≤ max M 0 := le_max_right ..
  have h' : BoundedJumps η (max M 0) :=
    h.mono fun _ hy => ⟨hy.1,hy.2.trans (le_max_left ..)⟩
  refine ⟨exponential_of_bounded hM h' hP, ⟨M,ae_var h
    (measurableSet_le continuous_abs.measurable measurable_const) (h.mono (fun _ hy => hy.2))⟩,?_⟩
  intro t
  have he : charFun (P : Measure ℝ) = fun u => Complex.exp (logFourier η u) := by
    funext u
    rw [hP u]
    simp [characteristic, logFourier]
  rw [he]
  convert (logFourier_deriv h t).cexp using 1
  simp


def dilate (P : ProbabilityMeasure ℝ) (ρ : ℝ) := P.map (fun x => ρ*x)
def dilateVar (R : VarianceMeasure) (ρ : ℝ) :=
  (ρ^2).toNNReal • R.map (fun x => ρ*x)

theorem dilateVar_mass (R : VarianceMeasure) (ρ : ℝ) :
    (dilateVar R ρ : Measure ℝ).real univ = ρ^2 * (R : Measure ℝ).real univ := by
  rw [dilateVar, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map, Measure.real,
    smul_apply, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ,
    ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (sq_nonneg _)]
  rfl

theorem ae_dilateVar {R : VarianceMeasure} {ρ : ℝ} {p : ℝ → Prop} (hp : MeasurableSet {x | p x})
    (ha : ∀ᵐ z ∂(R : Measure ℝ), p (ρ*z)) : ∀ᵐ z ∂(dilateVar R ρ : Measure ℝ), p z := by
  rw [dilateVar, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map]
  exact Measure.ae_smul_measure ((ae_map_iff (by fun_prop) hp).mpr ha) _

theorem JumpLaw.dilate {R : VarianceMeasure} {m : ℝ} (h : JumpLaw P m R) (ρ : ℝ) :
    JumpLaw (Canonical.dilate P ρ) (ρ*m) (dilateVar R ρ) := by
  obtain ⟨M,hM⟩ := h.bound
  refine ⟨?_,⟨|ρ| * M, ae_dilateVar (measurableSet_le continuous_abs.measurable measurable_const)
    (hM.mono fun z hz => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hz (abs_nonneg _))⟩,?_⟩
  · intro t
    apply (mgf_pos_iff (X := id)).mp
    rw [Canonical.dilate, ProbabilityMeasure.toMeasure_map, mgf_id_map (by fun_prop), mgf_const_mul]
    exact mgf_pos_iff.mpr (h.exp _)
  intro t
  have heq : varianceFourier (dilateVar R ρ) t = (ρ:ℂ)^2 * varianceFourier R (ρ*t) := by
    rw [varianceFourier, dilateVar, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map,
      integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg _),
      Complex.real_smul, Complex.ofReal_pow, integral_map (by fun_prop) (avgWave_continuous t).aestronglyMeasurable]
    congr 1
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    dsimp only [avgWave]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    unfold wave
    push_cast
    ring_nf
  have hcf : charFun (Canonical.dilate P ρ : Measure ℝ) = fun t => charFun (P:Measure ℝ) (ρ*t) :=
    funext fun _ => charFun_map_mul _ _
  rw [hcf,heq]
  convert (h.deriv (ρ*t)).scomp t ((hasDerivAt_id' t).const_mul ρ) using 1
  · rfl
  rw [Complex.real_smul]
  push_cast
  ring

theorem JumpLaw.combine {P' : ProbabilityMeasure ℝ} {m m' : ℝ} {R R' : VarianceMeasure}
    (h : JumpLaw P m R) (h' : JumpLaw P' m' R') : JumpLaw (addLaw P P') (m+m') (R+R') := by
  obtain ⟨a,ha⟩ := h.bound
  obtain ⟨b,hb⟩ := h'.bound
  refine ⟨h.exp.addLaw h'.exp, ⟨max a b, ?_⟩, ?_⟩
  · rw [FiniteMeasure.toMeasure_add, ae_add_measure_iff]
    exact ⟨ha.mono fun _ h => h.trans (le_max_left ..), hb.mono fun _ h => h.trans (le_max_right ..)⟩
  intro t
  have hi (ν : VarianceMeasure) : Integrable (avgWave t) (ν : Measure ℝ) :=
    Integrable.of_bound (avgWave_continuous _).aestronglyMeasurable 1
      (Eventually.of_forall fun z => avgWave_bound t z)
  have he : varianceFourier (R+R') t = varianceFourier R t + varianceFourier R' t := by
    rw [varianceFourier, FiniteMeasure.toMeasure_add, integral_add_measure (hi _) (hi _)]
    rfl
  have heq : charFun (addLaw P P' : Measure ℝ) = charFun (P : Measure ℝ) * charFun (P' : Measure ℝ) :=
    funext (addLaw_characteristic P P')
  rw [heq, he]
  convert (h.deriv t).mul (h'.deriv t) using 1
  rw [Pi.mul_apply]
  push_cast
  ring

def externalAtom (ρ : ℝ) : VarianceMeasure := ⟨Measure.dirac (-ρ), inferInstance⟩

def externalVar (ρ : ℝ) : VarianceMeasure :=
  (Barrier.intensity * ρ^2).toNNReal • externalAtom ρ

theorem external_jumpLaw (ρ : ℝ) :
    JumpLaw (poissonLaw ρ) (-Barrier.intensity * ρ) (externalVar ρ) := by
  refine ⟨poisson_exponential ρ, ⟨|ρ|, ?_⟩,?_⟩
  · rw [externalVar, FiniteMeasure.toMeasure_smul, externalAtom, FiniteMeasure.toMeasure_mk]
    apply Measure.ae_smul_measure
    simp
  intro t
  have hv : varianceFourier (externalVar ρ) t =
      (Barrier.intensity : ℂ) * (ρ:ℂ)^2 * avgWave t (-ρ) := by
    rw [varianceFourier, externalVar, FiniteMeasure.toMeasure_smul, externalAtom, FiniteMeasure.toMeasure_mk,
      integral_smul_nnreal_measure, NNReal.smul_def, Real.coe_toNNReal _
        (mul_nonneg Barrier.intensity_pos.le (sq_nonneg _)), integral_dirac, Complex.real_smul]
    push_cast
    rfl
  have hcf : charFun (poissonLaw ρ : Measure ℝ) = fun u : ℝ =>
      Complex.exp ((Barrier.intensity : ℂ) * (Complex.exp (-(ρ:ℂ)*u*Complex.I) - 1)) := by
    funext u
    rw [poisson_law ρ, characteristic, FiniteMeasure.toMeasure_zero, integral_zero_measure, zero_add]
  rw [hcf, hv]
  have hid := (hasDerivAt_id' t).ofReal_comp
  have h1 := (((((hid.const_mul (-(ρ:ℂ))).mul_const Complex.I).cexp).sub_const 1).const_mul
    (Barrier.intensity:ℂ)).cexp
  convert h1 using 1
  push_cast
  congr 1
  have hi := avgWave_eq t (-ρ)
  unfold wave at hi
  push_cast at hi
  linear_combination -(Barrier.intensity:ℂ)*ρ*Complex.I * hi -
    (Barrier.intensity:ℂ)*ρ^2*t*avgWave t (-ρ)*Complex.I_sq

end

end LargeKT.Canonical

