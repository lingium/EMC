module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Analytic comparison for unit positive jumps

Derive the comparison from inequalities for conditional moments or Laplace
transforms. The inputs here are explicit real functions and their derivatives.
Each probabilistic model must verify these hypotheses separately.
-/

@[expose] public section

open Filter Topology Set MeasureTheory Real

namespace LargeKT

noncomputable section

/-- Bounds for the mean and the window from conditional moments on the negative side. -/
theorem unit_jump_moment_bound {m V : ℝ} (hV : 0 ≤ V)
    (h : m ^ 2 ≤ (1 - V) * m + V) : m ≤ 1 ∧ m - (1 - V) ≤ V := by
  have hle : m ≤ 1 := by
    by_contra! hgt
    have hp := mul_pos (sub_pos.mpr hgt) (show 0 < m + V by linarith)
    nlinarith
  exact ⟨hle, by linarith⟩

/-- The cumulant of a unit jump. -/
def unitExponent (s : ℝ) := Real.exp (-s) - 1 + s

/-- The coefficient of the variance deficit in the tangent estimate. -/
def unitDeficit (s : ℝ) := s - 2 + (s + 2) * Real.exp (-s)

/-- The jump cumulant normalized by variance, with the Gaussian value at zero. -/
def jumpExponent (u s : ℝ) : ℝ :=
  if u = 0 then s ^ 2 / 2 else (Real.exp (-s * u) - 1 + s * u) / u ^ 2

def jumpSlope (u s : ℝ) : ℝ := if u = 0 then s else (1 - Real.exp (-s * u)) / u

private theorem mono_nonneg_ray {f d : ℝ → ℝ} (hf : ∀ s, 0 ≤ s → HasDerivAt f (d s) s)
    (hd : ∀ s, 0 < s → 0 ≤ d s) : MonotoneOn f (Ici 0) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _) (f' := d)
    (fun s hs => (hf s hs).continuousAt.continuousWithinAt) ?_ ?_
  · exact fun s hs => (hf s (interior_subset hs)).hasDerivWithinAt
  · rw [interior_Ici]
    exact hd

theorem unitExponent_deriv (s : ℝ) :
    HasDerivAt unitExponent (1 - Real.exp (-s)) s := by
  unfold unitExponent
  convert (((hasDerivAt_id' s).neg.exp).sub_const 1).add (hasDerivAt_id' s) using 1
  ring!

theorem unitDeficit_deriv (s : ℝ) :
    HasDerivAt unitDeficit (1 - (1 + s) * Real.exp (-s)) s := by
  unfold unitDeficit
  have hid := hasDerivAt_id' s
  convert (hid.sub_const 2).add ((hid.add_const 2).mul hid.neg.exp) using 1
  ring!

theorem unitDeficit_strictMono : StrictMonoOn unitDeficit (Ici 0) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici _)
    (f' := fun s => 1 - (1 + s) * Real.exp (-s))
    (fun s _ => (unitDeficit_deriv s).continuousAt.continuousWithinAt)
    (fun s _ => (unitDeficit_deriv s).hasDerivWithinAt) ?_
  rw [interior_Ici]
  intro s hs
  have hpos : 0 < s := hs
  rw [sub_pos, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _), add_comm]
  exact Real.add_one_lt_exp hpos.ne'

@[simp] theorem unitDeficit_zero : unitDeficit 0 = 0 := by norm_num [unitDeficit]

theorem unitDeficit_pos {s : ℝ} (hs : 0 < s) : 0 < unitDeficit s := by
  simpa only [unitDeficit_zero] using
    unitDeficit_strictMono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs.le) hs

theorem unitDeficit_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ unitDeficit s := by
  rcases hs.eq_or_lt with rfl | hp
  · simp
  · exact (unitDeficit_pos hp).le

theorem jumpExponent_deriv (u s : ℝ) : HasDerivAt (jumpExponent u) (jumpSlope u s) s := by
  have hid := hasDerivAt_id' s
  unfold jumpExponent jumpSlope
  by_cases hu : u = 0
  · simp only [hu, ↓reduceIte, sq]
    convert (hid.mul hid).div_const 2 using 1
    ring
  · simp only [hu, ↓reduceIte]
    convert ((((hid.neg.mul_const u).exp.sub_const 1).add (hid.mul_const u)).div_const (u ^ 2))
      using 1
    simp only [Pi.neg_apply]
    field_simp
    ring

theorem jumpSlope_deriv (u s : ℝ) : HasDerivAt (jumpSlope u) (Real.exp (-s * u)) s := by
  have hid := hasDerivAt_id' s
  unfold jumpSlope
  by_cases hu : u = 0
  · simpa [hu] using hid
  · simp only [hu, ↓reduceIte]
    convert (((hid.neg.mul_const u).exp.const_sub 1).div_const u) using 1
    simp only [Pi.neg_apply]
    field_simp


private theorem unitDeficit_second (s : ℝ) :
    HasDerivAt (fun x => 1 - (1 + x) * Real.exp (-x)) (s * Real.exp (-s)) s := by
  have hid := hasDerivAt_id' s
  convert ((hid.const_add 1).mul hid.neg.exp).const_sub 1 using 1
  ring!

/-- A tangent bound for the slope. The inequality `1 + s(1-u) ≤ exp (s(1-u))` controls the
derivative of the difference. -/
theorem jumpSlope_tangent (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    (1 - Real.exp (-s)) + (1 - u) * (1 - (1 + s) * Real.exp (-s)) ≤ jumpSlope u s := by
  let H := fun x => jumpSlope u x -
    ((1 - Real.exp (-x)) + (1 - u) * (1 - (1 + x) * Real.exp (-x)))
  let d := fun x => Real.exp (-x * u) - (Real.exp (-x) + (1 - u) * (x * Real.exp (-x)))
  have hd (x : ℝ) (_ : 0 ≤ x) : HasDerivAt H (d x) x := by
    have h := (jumpSlope_deriv u x).sub ((((hasDerivAt_id' x).neg.exp).const_sub 1).add
      ((unitDeficit_second x).const_mul (1 - u)))
    unfold H d
    convert h using 1
    ring!
  have hpos (x : ℝ) (_ : 0 < x) : 0 ≤ d x := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x * (1 - u))) (Real.exp_pos (-x)).le
    rw [← Real.exp_add, show x * (1 - u) + -x = -x * u by ring] at h
    unfold d
    linarith
  have h := mono_nonneg_ray hd hpos (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hzero : H 0 = 0 := by simp [H, jumpSlope]
  rw [hzero] at h
  exact sub_nonneg.mp h

theorem jumpSlope_lower {u s : ℝ} (hu : u ≤ 1) (hs : 0 ≤ s) :
    1 - Real.exp (-s) ≤ jumpSlope u s := by
  have h : (1 + s) * Real.exp (-s) ≤ 1 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _), add_comm]
    exact Real.add_one_le_exp s
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h)))
    (jumpSlope_tangent u hs)

/-- The tangent bound for the jump cumulant at the unit jump, including the Gaussian term at
`u = 0`. -/
theorem jumpExponent_tangent (u : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    unitExponent s + (1 - u) * unitDeficit s ≤ jumpExponent u s := by
  let H := fun x => jumpExponent u x - (unitExponent x + (1 - u) * unitDeficit x)
  let d := fun x => jumpSlope u x -
    ((1 - Real.exp (-x)) + (1 - u) * (1 - (1 + x) * Real.exp (-x)))
  have hd (x : ℝ) (_ : 0 ≤ x) : HasDerivAt H (d x) x :=
    (jumpExponent_deriv u x).sub ((unitExponent_deriv x).add ((unitDeficit_deriv x).const_mul (1 - u)))
  have hpos (x : ℝ) (hx : 0 < x) : 0 ≤ d x := sub_nonneg.mpr (jumpSlope_tangent u hx.le)
  have h := mono_nonneg_ray hd hpos (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hzero : H 0 = 0 := by simp [H, jumpExponent, unitExponent]
  rw [hzero] at h
  exact sub_nonneg.mp h


theorem jumpExponent_nonneg (u s : ℝ) : 0 ≤ jumpExponent u s := by
  unfold jumpExponent
  split
  · positivity
  · exact div_nonneg (by linarith [Real.add_one_le_exp (-s * u)]) (sq_nonneg _)

theorem jumpSlope_upper {u s : ℝ} (hu : 0 ≤ u) : jumpSlope u s ≤ s := by
  rcases hu.eq_or_lt with rfl | hp
  · simp [jumpSlope]
  · rw [jumpSlope, ite_eq_right hp.ne', div_le_iff₀ hp]
    linarith [Real.add_one_le_exp (-s * u)]

theorem jumpExponent_upper {u s : ℝ} (hu : 0 ≤ u) (hs : 0 ≤ s) :
    jumpExponent u s ≤ s ^ 2 / 2 := by
  let H := fun x => jumpExponent 0 x - jumpExponent u x
  have hd (x : ℝ) (_ : 0 ≤ x) : HasDerivAt H (x - jumpSlope u x) x := by
    simpa only [H, jumpSlope, ite_true] using!
      (jumpExponent_deriv 0 x).sub (jumpExponent_deriv u x)
  have h := mono_nonneg_ray (d := fun x => x - jumpSlope u x) hd
    (fun _ _ => sub_nonneg.mpr (jumpSlope_upper hu)) (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  have hzero : H 0 = 0 := by simp [H, jumpExponent]
  rw [hzero] at h
  simpa [jumpExponent] using sub_nonneg.mp h

/-- The finite variance measure places the Gaussian component at zero and weights the jump
measure by squared jump size. -/
def varianceLoss (μ : Measure ℝ) := ∫ u, (1 - u) ∂μ

variable {μ : Measure ℝ} [IsFiniteMeasure μ]

private theorem unit_interval_integrable (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) :
    Integrable (fun u => 1 - u) μ := by
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [hμ] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.2)]
  exact sub_le_self _ hu.1

theorem varianceLoss_bounds (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) :
    0 ≤ varianceLoss μ ∧ varianceLoss μ ≤ μ.real univ := by
  unfold varianceLoss
  constructor
  · exact integral_nonneg_of_ae (hμ.mono fun _ hu => sub_nonneg.mpr hu.2)
  · have h := integral_mono_ae (unit_interval_integrable hμ) (integrable_const (1 : ℝ))
      (hμ.mono fun _ hu => sub_le_self 1 hu.1)
    simpa using h

theorem integrated_jump_tangent (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) {s : ℝ} (hs : 0 ≤ s) :
    μ.real univ * unitExponent s + varianceLoss μ * unitDeficit s ≤
      ∫ u, jumpExponent u s ∂μ := by
  have hj : Integrable (fun u => jumpExponent u s) μ := by
    refine (integrable_const (μ := μ) (s ^ 2 / 2)).mono' ?_ ?_
    · have h : Measurable (fun u => jumpExponent u s) := by
        unfold jumpExponent
        exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)
      exact h.aestronglyMeasurable
    · filter_upwards [hμ] with u hu
      rw [Real.norm_eq_abs, abs_of_nonneg (jumpExponent_nonneg u s)]
      exact jumpExponent_upper hu.1 hs
  have h := integral_mono ((integrable_const (unitExponent s)).add
    ((unit_interval_integrable hμ).mul_const (unitDeficit s))) hj (fun u => jumpExponent_tangent u hs)
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) ((unit_interval_integrable hμ).mul_const _),
    integral_const, smul_eq_mul, integral_mul_const] at h
  exact h

/-- A vanishing deficit forces the entire variance measure to concentrate at the unit
positive jump. -/
theorem variance_measure_of_zero_loss (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1)
    (hzero : varianceLoss μ = 0) : μ = μ univ • Measure.dirac 1 := by
  have h₀ : (0 : ℝ → ℝ) ≤ᵐ[μ] fun u => 1 - u := hμ.mono fun _ hu => sub_nonneg.mpr hu.2
  have h := (integral_eq_zero_iff_of_nonneg_ae h₀ (unit_interval_integrable hμ)).mp hzero
  have h1 : ∀ᵐ u ∂μ, u = 1 := h.mono fun _ hu => (sub_eq_zero.mp hu).symm
  refine Measure.ext fun s hs => ?_
  rw [smul_apply, smul_eq_mul]
  by_cases hmem : (1 : ℝ) ∈ s
  · rw [Measure.dirac_apply_of_mem hmem, mul_one]
    exact measure_congr (h1.mono fun u hu => by simp [hu, hmem])
  · rw [Measure.dirac_apply' _ hs, indicator_of_notMem hmem, mul_zero]
    exact measure_eq_zero_iff_ae_notMem.mpr (h1.mono fun u hu => by rwa [hu])


/-- If the nonnegative half-line contributes a bounded remainder to the left Laplace
transform, the strictly negative half-line determines the normalized limit. -/
theorem normalized_laplace_limit {K T : ℝ → ℝ} {F M : ℝ} (hF : 0 < F)
    (hgrow : Tendsto K atTop atTop)
    (hrest : ∀ s, 0 ≤ s → |Real.exp (K s) - F * T s| ≤ M) :
    Tendsto (fun s => T s * Real.exp (-(K s))) atTop (𝓝 (1 / F)) := by
  have hlim := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hgrow).const_mul (M / F)
  rw [mul_zero] at hlim
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  simp only [Function.comp_apply, Real.norm_eq_abs]
  have hE : 0 < Real.exp (K s) := Real.exp_pos _
  have heq : T s * Real.exp (-(K s)) - 1 / F =
      -(Real.exp (K s) - F * T s) / F * Real.exp (-(K s)) := by
    rw [Real.exp_neg]
    field_simp
    ring
  rw [heq, abs_mul, abs_div, abs_neg, abs_of_pos hF, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hrest s hs) hF.le)
    (Real.exp_pos _).le

theorem tilted_deriv {T K : ℝ → ℝ} {t k s : ℝ}
    (hT : HasDerivAt T t s) (hK : HasDerivAt K k s) :
    HasDerivAt (fun x => T x * Real.exp (-(K x))) ((t - k * T s) * Real.exp (-(K s))) s := by
  convert hT.mul hK.neg.exp using 1
  ring!

theorem poisson_majorant_deriv (V s : ℝ) :
    HasDerivAt (fun x => Real.exp (V * (1 - Real.exp (-x))))
      (V * Real.exp (-s + V * (1 - Real.exp (-s)))) s := by
  have h := ((((hasDerivAt_id' s).neg.exp).const_sub 1).const_mul V).exp
  convert h using 1
  rw [Real.exp_add]
  ring!

/-- A derivative gap of at least `gap` on `[1,2]` gives a limiting gap of at least `gap`. -/
private theorem limit_gap_of_deriv {H d : ℝ → ℝ} {L gap : ℝ} (h0 : H 0 = 0)
    (hd : ∀ s, 0 ≤ s → HasDerivAt H (d s) s) (hpos : ∀ s, 0 < s → 0 ≤ d s)
    (hgap : ∀ s ∈ Icc (1 : ℝ) 2, gap ≤ d s) (hlim : Tendsto H atTop (𝓝 L)) : gap ≤ L := by
  have hmono := mono_nonneg_ray hd hpos
  have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_le_one
  have haux (x : ℝ) (hx : x ∈ Icc (1 : ℝ) 2) :
      HasDerivAt (fun s => H s - gap * s) (d x - gap) x := by
    simpa only [mul_one] using! (hd x (zero_le_one.trans hx.1)).sub ((hasDerivAt_id' x).const_mul gap)
  have hmono' : MonotoneOn (fun s => H s - gap * s) (Icc 1 2) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := fun x => d x - gap)
      (fun x hx => (haux x hx).continuousAt.continuousWithinAt)
      (fun x hx => (haux x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => sub_nonneg.mpr (hgap x (interior_subset hx)))
  have h2 := hmono' (left_mem_Icc.mpr one_le_two) (right_mem_Icc.mpr one_le_two) one_le_two
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs
  have hh := hmono (mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2))
    (mem_Ici.mpr (by linarith : 0 ≤ s)) hs
  linarith

/-- A continuous margin quantifies strictness and passes to the truncation limit. -/
def varianceGap (V D : ℝ) := V * Real.exp (-2) * (1 - Real.exp (-(D * unitDeficit 1)))

theorem varianceGap_pos {V D : ℝ} (hV : 0 < V) (hD : 0 < D) : 0 < varianceGap V D :=
  mul_pos (mul_pos hV (Real.exp_pos _)) (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hD (unitDeficit_pos zero_lt_one)))))


/-- Differential form of the variance comparison. The initial value, truncation remainder,
derivative inequality and lower bound for the cumulant can each be checked separately. A
positive deficit yields an explicit strict margin. -/
theorem unit_jump_gap_of_laplace {T K t k : ℝ → ℝ} {V D F : ℝ}
    (hV : 0 ≤ V) (hD : 0 ≤ D) (hF : 0 < F) (hT0 : T 0 = 1) (hK0 : K 0 = 0)
    (hT : ∀ s, 0 ≤ s → HasDerivAt T (t s) s) (hK : ∀ s, 0 ≤ s → HasDerivAt K (k s) s)
    (hrest : ∀ s, 0 ≤ s → |Real.exp (K s) - F * T s| ≤ 1)
    (hforce : ∀ s, 0 ≤ s → t s - k s * T s ≤ V)
    (hlower : ∀ s, 0 ≤ s → s + V * (Real.exp (-s) - 1) + D * unitDeficit s ≤ K s) :
    varianceGap V D ≤ Real.exp V - 1 / F := by
  let U := fun s => -s + V * (1 - Real.exp (-s))
  let H := fun s => Real.exp (V * (1 - Real.exp (-s))) - T s * Real.exp (-(K s))
  let d := fun s => V * Real.exp (U s) - (t s - k s * T s) * Real.exp (-(K s))
  have haux (s : ℝ) (hs : 0 ≤ s) :
      V * Real.exp (U s) * (1 - Real.exp (-(D * unitDeficit s))) ≤ d s := by
    have h1 : Real.exp (-(K s)) ≤ Real.exp (U s) * Real.exp (-(D * unitDeficit s)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      unfold U
      linarith [hlower s hs]
    have h2 := (mul_le_mul_of_nonneg_right (hforce s hs) (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h1 hV)
    unfold d
    linarith
  have hgrow : Tendsto K atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (b + V)] with s hs hbs
    linarith [hlower s hs, mul_nonneg hD (unitDeficit_nonneg hs),
      mul_nonneg hV (Real.exp_pos (-s)).le]
  have hlim : Tendsto H atTop (𝓝 (Real.exp V - 1 / F)) := by
    have hbase := ((tendsto_const_nhds (x := (1 : ℝ))).sub
      Real.tendsto_exp_neg_atTop_nhds_zero).const_mul V
    rw [sub_zero, mul_one] at hbase
    exact hbase.rexp.sub (normalized_laplace_limit hF hgrow hrest)
  refine limit_gap_of_deriv (d := d) ?_ ?_ ?_ ?_ hlim
  · simp [H, hT0, hK0]
  · intro s hs
    exact (poisson_majorant_deriv V s).sub (tilted_deriv (hT s hs) (hK s hs))
  · intro s hs
    refine le_trans ?_ (haux s hs.le)
    exact mul_nonneg (mul_nonneg hV (Real.exp_pos _).le)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hD (unitDeficit_nonneg hs.le)))))
  · intro s hs
    obtain ⟨h1, h2⟩ := hs
    have hp : 0 ≤ s := zero_le_one.trans h1
    have hU : -2 ≤ U s := by
      unfold U
      exact le_add_of_le_of_nonneg (neg_le_neg h2)
        (mul_nonneg hV (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hp))))
    have hJ := unitDeficit_strictMono.monotoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr hp) h1
    refine le_trans ?_ (haux s hp)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU) hV)
      (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hJ hD))) _)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (mul_nonneg hD (unitDeficit_nonneg zero_le_one)))))
      (mul_nonneg hV (Real.exp_pos _).le)

/-- The margin persists in the numerical limits obtained by weak approximation. -/
theorem varianceGap_limit {V D F : ℕ → ℝ} {v d p : ℝ}
    (hV : Tendsto V atTop (𝓝 v)) (hD : Tendsto D atTop (𝓝 d))
    (hF : Tendsto F atTop (𝓝 p)) (hp : 0 < p)
    (hgap : ∀ᶠ j in atTop, varianceGap (V j) (D j) ≤ Real.exp (V j) - 1 / F j) :
    varianceGap v d ≤ Real.exp v - 1 / p := by
  have h := (hV.mul_const (Real.exp (-2))).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub
    ((hD.mul_const (unitDeficit 1)).neg.rexp))
  exact le_of_tendsto_of_tendsto h (hV.rexp.sub (tendsto_const_nhds.div hF hp.ne')) hgap

/-- The numerical variance comparison. Equality requires the second and third jump moments
to coincide. -/
theorem variance_comparison_of_gap {V D F : ℝ} (hD : 0 ≤ D) (hDV : D ≤ V) (hF : 0 < F)
    (hgap : varianceGap V D ≤ Real.exp V - 1 / F) :
    Real.exp (-V) ≤ F ∧ (F = Real.exp (-V) → D = 0) := by
  have hnonneg : 0 ≤ varianceGap V D := by
    rcases hD.eq_or_lt with h0 | hpos
    · simp [varianceGap, ← h0]
    · exact (varianceGap_pos (hpos.trans_le hDV) hpos).le
  constructor
  · rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos _), mul_comm]
    exact (div_le_iff₀ hF).mp (sub_nonneg.mp (hnonneg.trans hgap))
  · intro heq
    by_contra hn
    have hpos := hD.lt_of_ne (Ne.symm hn)
    have hstrict := (varianceGap_pos (hpos.trans_le hDV) hpos).trans_le hgap
    rw [heq, Real.exp_neg, one_div, inv_inv, sub_self] at hstrict
    exact (lt_irrefl _ hstrict)


/-- Express the cumulant through the variance measure and use the two conditional moment
bounds and exponential test bound from integration by parts over the windows. The
equality case identifies the variance measure. -/
theorem variance_comparison_of_laplace {T K t k : ℝ → ℝ} {V F m : ℝ}
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (hV : μ.real univ = V)
    (hF : 0 < F) (hT0 : T 0 = 1)
    (hT : ∀ s, 0 ≤ s → HasDerivAt T (t s) s) (hK : ∀ s, 0 ≤ s → HasDerivAt K (k s) s)
    (hform : ∀ s, 0 ≤ s → K s = (1 - V) * s + ∫ u, jumpExponent u s ∂μ)
    (hrest : ∀ s, 0 ≤ s → |Real.exp (K s) - F * T s| ≤ 1)
    (hm : m ^ 2 ≤ (1 - V) * m + V) (hforce : ∀ s, 0 ≤ s → t s - k s * T s ≤ m - (1 - V)) :
    Real.exp (-V) ≤ F ∧ (F = Real.exp (-V) → μ = μ univ • Measure.dirac 1) := by
  have hV0 : 0 ≤ V := hV ▸ measureReal_nonneg
  obtain ⟨hD, hDV⟩ := varianceLoss_bounds hμ
  have hc := (unit_jump_moment_bound hV0 hm).2
  have hK0 : K 0 = 0 := by rw [hform 0 le_rfl]; simp [jumpExponent]
  have hgap : varianceGap V (varianceLoss μ) ≤ Real.exp V - 1 / F := by
    refine unit_jump_gap_of_laplace hV0 hD hF hT0 hK0 hT hK hrest
      (fun s hs => (hforce s hs).trans hc) ?_
    intro s hs
    have hint := integrated_jump_tangent hμ hs
    rw [hV, unitExponent] at hint
    rw [hform s hs]
    linarith
  have h := variance_comparison_of_gap hD (hDV.trans_eq hV) hF hgap
  exact ⟨h.1, fun heq => variance_measure_of_zero_loss hμ (h.2 heq)⟩

omit [IsFiniteMeasure μ] in
/-- After removing jumps of size greater than one, equality in the canonical energy identity
forces the drift and the large-jump measure to vanish. The remaining variance measure is
a unit point mass. -/
theorem unit_energy_of_variance_comparison {ν : Measure ℝ} [IsFiniteMeasure ν] {V c F p : ℝ}
    (hV : μ.real univ = V) (hc : 0 ≤ c) (hν : ∀ᵐ u ∂ν, 1 < u)
    (hfin : Integrable (fun u => u) ν) (henergy : V + (∫ u, u ∂ν) + c = 1)
    (hbound : Real.exp (-V) ≤ F ∧ (F = Real.exp (-V) → μ = μ univ • Measure.dirac 1))
    (hnoLarge : Real.exp (-ν.real univ) * F ≤ p) :
    Real.exp (-1) ≤ p ∧
      (p = Real.exp (-1) → c = 0 ∧ ν = 0 ∧ V = 1 ∧ μ = Measure.dirac 1) := by
  have hmass : ν.real univ ≤ ∫ u, u ∂ν := by
    have h := integral_mono_ae (integrable_const 1) hfin (hν.mono fun _ hu => hu.le)
    simpa using h
  have he : Real.exp (-1) ≤ Real.exp (-ν.real univ) * Real.exp (-V) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hf := mul_le_mul_of_nonneg_left hbound.1 (Real.exp_pos (-ν.real univ)).le
  refine ⟨(he.trans hf).trans hnoLarge, ?_⟩
  intro hp
  have hF : F = Real.exp (-V) := by
    apply le_antisymm _ hbound.1
    exact le_of_mul_le_mul_left (hnoLarge.trans (hp.le.trans he)) (Real.exp_pos _)
  have heq := le_antisymm he (hf.trans (hnoLarge.trans_eq hp))
  rw [← Real.exp_add, Real.exp_eq_exp] at heq
  have hzero : (∫ u, u - 1 ∂ν) = 0 := by
    rw [integral_sub hfin (integrable_const _), integral_const, smul_eq_mul, mul_one]
    linarith
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[ν] fun u => u - 1 := hν.mono fun _ hu => sub_nonneg.mpr hu.le
  have haez := (integral_eq_zero_iff_of_nonneg_ae hnn (hfin.sub (integrable_const _))).mp hzero
  have hν0 : ν = 0 := by
    apply Measure.measure_univ_eq_zero.mp
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hν, haez] with u hu hzu
    exact False.elim ((sub_pos.mpr hu).ne' hzu)
  have hc0 : c = 0 := by linarith
  have hV1 : V = 1 := by rw [hν0, hc0] at henergy; simpa using henergy
  have hunit : μ univ = 1 := (ENNReal.toReal_eq_one_iff _).mp (hV.trans hV1)
  exact ⟨hc0, hν0, hV1, by rw [hbound.2 hF, hunit, one_smul]⟩


/-- The reference cumulant in the differential comparison. -/
def contactExponent (v b a ρ s : ℝ) :=
  (v - b) * unitExponent s + b * s ^ 2 / 2 + a * (Real.exp (ρ * s) - 1)

def contactSlope (v b a ρ s : ℝ) :=
  (v - b) * (1 - Real.exp (-s)) + b * s + a * ρ * Real.exp (ρ * s)

def contactSource (v b a ρ w s : ℝ) :=
  v + ρ * b * s + a * ρ * w * Real.exp (ρ * s)

theorem contactExponent_deriv (v b a ρ s : ℝ) :
    HasDerivAt (contactExponent v b a ρ) (contactSlope v b a ρ s) s := by
  have hid := hasDerivAt_id' s
  have h := (((unitExponent_deriv s).const_mul (v - b)).add
    (((hid.mul hid).const_mul b).div_const 2)).add
    ((((hid.const_mul ρ).exp).sub_const 1).const_mul a)
  unfold contactExponent contactSlope
  simp only [sq]
  convert h using 1
  ring!

/-- A strictly positive lower bound for the derivative of the comparison function forces the
reciprocal of its exponential to tend to zero. -/
private theorem contact_growth {K k : ℝ → ℝ} {v b a ρ : ℝ} (ha : 0 < a)
    (hρ : 0 < ρ) (hb : 0 ≤ b) (hbv : b ≤ v)
    (hK : ∀ s, 0 ≤ s → HasDerivAt K (k s) s)
    (hk : ∀ s, 0 ≤ s → contactSlope v b a ρ s ≤ k s) :
    Tendsto K atTop atTop := by
  have hp := mul_pos ha hρ
  have hmono : MonotoneOn (fun s => K s - a * ρ * s) (Ici 0) := by
    refine mono_nonneg_ray (d := fun s => k s - a * ρ) ?_ ?_
    · intro s hs
      simpa only [mul_one] using! (hK s hs).sub ((hasDerivAt_id' s).const_mul (a * ρ))
    · intro s hs
      apply sub_nonneg.mpr
      refine le_trans ?_ (hk s hs.le)
      unfold contactSlope
      refine le_add_of_nonneg_of_le (add_nonneg ?_ (mul_nonneg hb hs.le)) ?_
      · exact mul_nonneg (sub_nonneg.mpr hbv)
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs.le)))
      · exact le_mul_of_one_le_right hp.le
          (Real.one_le_exp_iff.mpr (mul_nonneg hρ.le hs.le))
  refine tendsto_atTop.mpr fun r => ?_
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((r - K 0) / (a * ρ))]
    with s hs hr
  have h := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hs) hs
  linarith [(div_le_iff₀ hp).mp hr]

/-- Differential comparison for contact windows. Derivative estimates on the actual Laplace
transform exclude a bounded differentiable function satisfying the strict pointwise
comparison. -/
theorem no_contact_barrier_of_laplace {K T k t : ℝ → ℝ} {v b a ρ w F : ℝ}
    (hF : 0 < F) (ha : 0 < a) (hρ : 0 < ρ) (hb : 0 ≤ b) (hbv : b ≤ v)
    (hK0 : K 0 = 0) (hT0 : T 0 = 1)
    (hK : ∀ s, 0 ≤ s → HasDerivAt K (k s) s) (hT : ∀ s, 0 ≤ s → HasDerivAt T (t s) s)
    (hrest : ∀ s, 0 ≤ s → |Real.exp (K s) - F * T s| ≤ 1)
    (hk : ∀ s, 0 ≤ s → contactSlope v b a ρ s ≤ k s)
    (hforce : ∀ s, 0 ≤ s → t s - k s * T s ≤
      contactSource v b a ρ w s + ρ * (k s - contactSlope v b a ρ s)) :
    ¬ ∃ (B d : ℝ → ℝ) (M : ℝ), B 0 = (1 - F) / F ∧
      (∀ s, 0 ≤ s → HasDerivAt B (d s) s) ∧ (∀ s, 0 ≤ s → |B s| ≤ M) ∧
      (∀ s, 0 ≤ s → ρ ≤ B s) ∧
      (∀ s, 0 ≤ s → contactSource v b a ρ w s < contactSlope v b a ρ s * B s - d s) := by
  rintro ⟨B, d, M, hB0, hB, hbd, hBρ, hstrict⟩
  let H := fun s => (T s + B s) * Real.exp (-(K s))
  let L := fun s => (t s + d s - k s * (T s + B s)) * Real.exp (-(K s))
  have hder (s : ℝ) (hs : 0 ≤ s) : HasDerivAt H (L s) s :=
    tilted_deriv ((hT s hs).add (hB s hs)) (hK s hs)
  have hmono : StrictAntiOn H (Ici 0) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _) (f' := L)
      (fun s hs => (hder s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hder s (interior_subset hs)).hasDerivWithinAt) ?_
    intro s hs
    have hs' : 0 ≤ s := interior_subset hs
    refine mul_neg_of_neg_of_pos ?_ (Real.exp_pos _)
    have hx := mul_le_mul_of_nonneg_left (hBρ s hs') (sub_nonneg.mpr (hk s hs'))
    linarith [hforce s hs', hstrict s hs']
  have h0 : H 0 = 1 / F := by
    unfold H
    rw [hK0, hT0, hB0, neg_zero, Real.exp_zero, mul_one]
    field_simp
    ring
  have hlim : Tendsto H atTop (𝓝 (1 / F)) := by
    refine normalized_laplace_limit (K := K) (T := fun s => T s + B s) (M := 1 + F * M)
      hF (contact_growth ha hρ hb hbv hK hk) ?_
    intro s hs
    rw [mul_add, ← sub_sub]
    refine le_trans (abs_sub _ _) (add_le_add (hrest s hs) ?_)
    rw [abs_mul, abs_of_pos hF]
    exact mul_le_mul_of_nonneg_left (hbd s hs) hF.le
  have h1 := hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr zero_le_one) zero_lt_one
  rw [h0] at h1
  apply not_le.mpr h1
  apply le_of_tendsto hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
  exact hmono.antitoneOn (mem_Ici.mpr zero_le_one) (mem_Ici.mpr (zero_le_one.trans hs)) hs


theorem jumpSlope_neg_lower {z s : ℝ} (hz : 0 ≤ z) : s ≤ jumpSlope (-z) s := by
  rcases hz.eq_or_lt with rfl | hp
  · simp [jumpSlope]
  · rw [jumpSlope, ite_eq_right (neg_ne_zero.mpr hp.ne'), le_div_iff_of_neg (neg_neg_of_pos hp)]
    linarith [Real.add_one_le_exp (-s * -z)]

theorem jumpSlope_neg_upper {z s ρ : ℝ} (hz : 0 ≤ z) (hzρ : z ≤ ρ) (hs : 0 ≤ s) :
    jumpSlope (-z) s ≤ s * Real.exp (s * ρ) := by
  have heq : jumpSlope (-z) s = jumpSlope z s * Real.exp (s * z) := by
    rcases hz.eq_or_lt with rfl | hp
    · simp [jumpSlope]
    rw [jumpSlope, jumpSlope, ite_eq_right (neg_ne_zero.mpr hp.ne'), ite_eq_right hp.ne',
      neg_mul_neg, neg_mul, Real.exp_neg]
    have hE := (Real.exp_pos (s * z)).ne'
    field_simp
    ring
  rw [heq]
  exact (mul_le_mul_of_nonneg_right (jumpSlope_upper hz) (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzρ hs)) hs)

private theorem jumpSlope_measurable (s : ℝ) : Measurable (fun u => jumpSlope u s) := by
  unfold jumpSlope
  exact Measurable.ite (measurableSet_singleton 0) measurable_const (by fun_prop)

/-- The two variance measures and the window bound at negative jumps imply the two
inequalities for differential comparison. The positive side has mass `v-b`. Negative
jumps and the Gaussian component together have mass `b`, with the Gaussian component at
zero. -/
theorem contact_bounds_of_windows {ν : Measure ℝ} [IsFiniteMeasure ν]
    {v b a ρ w s C k r : ℝ} {P : ℝ → ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) ρ)
    (hpos : μ.real univ = v - b) (hneg : ν.real univ = b)
    (hP : Measurable P) (hw : ∀ᵐ z ∂ν, 0 ≤ P z ∧ P z ≤ z) (hC : C ≤ v)
    (hk : k = (∫ u, jumpSlope u s ∂μ) + (∫ z, jumpSlope (-z) s ∂ν) +
      a * ρ * Real.exp (ρ * s))
    (hr : r ≤ C + (∫ z, P z * jumpSlope (-z) s ∂ν) + a * ρ * w * Real.exp (ρ * s)) :
    contactSlope v b a ρ s ≤ k ∧
      r ≤ contactSource v b a ρ w s + ρ * (k - contactSlope v b a ρ s) := by
  have hi : Integrable (fun u => jumpSlope u s) μ := by
    refine (integrable_const (μ := μ) s).mono' (jumpSlope_measurable s).aestronglyMeasurable ?_
    filter_upwards [hμ] with u hu
    have h0 := (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))).trans
      (jumpSlope_lower hu.2 hs)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact jumpSlope_upper hu.1
  have hjm : Measurable (fun z => jumpSlope (-z) s) :=
    (jumpSlope_measurable s).comp measurable_id.neg
  have hj : Integrable (fun z => jumpSlope (-z) s) ν := by
    refine (integrable_const (μ := ν) (s * Real.exp (s * ρ))).mono' hjm.aestronglyMeasurable ?_
    filter_upwards [hν] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (hs.trans (jumpSlope_neg_lower hz.1))]
    exact jumpSlope_neg_upper hz.1 hz.2 hs
  have hterm : ∀ᵐ z ∂ν, 0 ≤ P z * jumpSlope (-z) s ∧
      P z * jumpSlope (-z) s ≤ ρ * jumpSlope (-z) s := by
    filter_upwards [hν, hw] with z hz hp
    have h0 := hs.trans (jumpSlope_neg_lower hz.1)
    exact ⟨mul_nonneg hp.1 h0, mul_le_mul_of_nonneg_right (hp.2.trans hz.2) h0⟩
  have hji : Integrable (fun z => P z * jumpSlope (-z) s) ν := by
    refine (hj.const_mul ρ).mono' (hP.mul hjm).aestronglyMeasurable ?_
    filter_upwards [hterm] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  have h1 := integral_mono_ae (integrable_const (1 - Real.exp (-s))) hi
    (hμ.mono fun _ hu => jumpSlope_lower hu.2 hs)
  have h2 := integral_mono_ae (integrable_const s) hj (hν.mono fun _ hz => jumpSlope_neg_lower hz.1)
  have h3 := integral_mono_ae hji (hj.const_mul ρ) (hterm.mono fun _ hz => hz.2)
  rw [integral_const, smul_eq_mul, hpos] at h1
  rw [integral_const, smul_eq_mul, hneg] at h2
  rw [integral_const_mul] at h3
  unfold contactSlope contactSource
  constructor
  · linarith
  · linarith [mul_le_mul_of_nonneg_left h1 hρ, congrArg (fun x => ρ * x) hk]


/-- Window estimates exclude a contact comparison function. The probabilistic inputs are an
integral representation of the cumulant derivative, the integration-by-parts bound for
truncated test functions, and a remainder bound on the nonnegative half-line. -/
theorem no_contact_barrier_of_windows {ν : Measure ℝ} [IsFiniteMeasure ν]
    {K T k t P : ℝ → ℝ} {v b a ρ w F C : ℝ}
    (hF : 0 < F) (ha : 0 < a) (hρ : 0 < ρ)
    (hμ : ∀ᵐ u ∂μ, u ∈ Icc (0 : ℝ) 1) (hν : ∀ᵐ z ∂ν, z ∈ Icc (0 : ℝ) ρ)
    (hpos : μ.real univ = v - b) (hneg : ν.real univ = b)
    (hP : Measurable P) (hw : ∀ᵐ z ∂ν, 0 ≤ P z ∧ P z ≤ z) (hC : C ≤ v)
    (hK0 : K 0 = 0) (hT0 : T 0 = 1)
    (hK : ∀ s, 0 ≤ s → HasDerivAt K (k s) s) (hT : ∀ s, 0 ≤ s → HasDerivAt T (t s) s)
    (hrest : ∀ s, 0 ≤ s → |Real.exp (K s) - F * T s| ≤ 1)
    (hk : ∀ s, 0 ≤ s → k s = (∫ u, jumpSlope u s ∂μ) + (∫ z, jumpSlope (-z) s ∂ν) +
      a * ρ * Real.exp (ρ * s))
    (ht : ∀ s, 0 ≤ s → t s - k s * T s ≤ C +
      (∫ z, P z * jumpSlope (-z) s ∂ν) + a * ρ * w * Real.exp (ρ * s)) :
    ¬ ∃ (B d : ℝ → ℝ) (M : ℝ), B 0 = (1 - F) / F ∧
      (∀ s, 0 ≤ s → HasDerivAt B (d s) s) ∧ (∀ s, 0 ≤ s → |B s| ≤ M) ∧
      (∀ s, 0 ≤ s → ρ ≤ B s) ∧
      (∀ s, 0 ≤ s → contactSource v b a ρ w s < contactSlope v b a ρ s * B s - d s) := by
  have hb : 0 ≤ b := measureReal_nonneg.trans_eq hneg
  have hbv : b ≤ v := sub_nonneg.mp (measureReal_nonneg.trans_eq hpos)
  have h (s : ℝ) (hs : 0 ≤ s) := contact_bounds_of_windows hs hρ.le hμ hν hpos hneg hP hw hC
    (hk s hs) (ht s hs)
  exact no_contact_barrier_of_laplace hF ha hρ hb hbv hK0 hT0 hK hT hrest
    (fun s hs => (h s hs).1) (fun s hs => (h s hs).2)

end

end LargeKT

