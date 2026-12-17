module

public import LargeKT.Primitives

/-! Conditional first moment of the negative part for a centered law with
negative jumps bounded below. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory

namespace LargeKT.Halfline

open Canonical Barrier

noncomputable section

variable {X : ProbabilityMeasure ℝ} {R : VarianceMeasure} {ρ v : ℝ}

theorem mean_root (hr : 0 < ρ) (hv : 0 < v) :
    ρ < positiveMean ρ v ∧ (positiveMean ρ v)^2 = v + ρ * positiveMean ρ v := by
  have h : ρ < Real.sqrt (ρ^2 + 4*v) := by
    rw [Real.lt_sqrt hr.le]
    linarith
  unfold positiveMean
  constructor
  · linarith
  · linarith [Real.sq_sqrt (by positivity : 0 ≤ ρ^2 + 4*v)]

theorem neg_int {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (fun x : ℝ => x) μ) : Integrable (shortfall 0) μ := by
  refine h.norm.mono' (shortfall_cont 0).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using shortfall_bound 0 x

theorem neg_mean (μ : Measure ℝ) :
    (∫ x, shortfall 0 x ∂μ) = ∫ x in Iio 0, -x ∂μ := by
  have he : shortfall 0 = (Iio 0).indicator (fun x : ℝ => -x) := by
    ext x
    by_cases h : x < 0 <;> simp [shortfall, below_formula, h]
  rw [he, integral_indicator measurableSet_Iio]

private theorem spread_bound (hr : 0 < ρ) (X : ProbabilityMeasure ℝ)
    {z : ℝ} (hz : -ρ ≤ z) :
    jumpAverage X (below (-ρ)) z ≤ failure X := by
  have hi : Integrable (fun x => linearAverage (below (-ρ)) x z) (X : Measure ℝ) := by
    have hg : Integrable (fun p : ℝ × ℝ => below (-ρ) (p.1 + p.2*z))
        ((X : Measure ℝ).prod segment) := by
      apply Integrable.of_bound ((below_measurable _).comp (by fun_prop)).aestronglyMeasurable 1
      exact Eventually.of_forall (fun p => by
        simp only [Function.comp_apply, Real.norm_of_nonneg (below_nonneg ..)]; exact below_le ..)
    exact hg.integral_prod_left
  rw [jumpAverage, Canonical.failure, ← below_average]
  refine integral_mono hi (below_int ..) ?_
  intro x
  let f := fun u => below (-ρ) (x + u*z)
  have hint : Integrable f segment := Integrable.of_bound
    ((below_measurable _).comp (by fun_prop)).aestronglyMeasurable 1
    (Eventually.of_forall fun u => by
      unfold f
      simp only [Real.norm_of_nonneg (below_nonneg ..)]; exact below_le ..)
  have hle : ∫ u, f u ∂segment ≤ ∫ _u : ℝ, below 0 x ∂segment := by
    apply integral_mono_ae hint (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := volume)
      (measurableSet_Icc (a := (0:ℝ)) (b := 1))] with u hu
    have h₁ := mul_le_mul_of_nonneg_left hz hu.1
    have h₂ := mul_le_mul_of_nonneg_right hu.2 hr.le
    dsimp only [f]
    rw [below_formula, below_formula]
    split_ifs <;> linarith
  simpa only [integral_const, probReal_univ, one_smul] using! hle

private theorem short_product_int (hr : 0 < ρ) (h : Exponential X) :
    Integrable (fun x => (0-x) * shortfall (-ρ) x) (X : Measure ℝ) := by
  apply h.second.mono' (by have := shortfall_cont (-ρ); fun_prop)
  refine Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs, shortfall, below_formula]
  split
  · rw [mul_one, abs_of_nonneg (by nlinarith : 0 ≤ (0-x)*(-ρ-x))]
    nlinarith
  · simp [sq_nonneg]

theorem negative_part_bound (h : JumpLaw X 0 R) (hr : 0 < ρ)
    (hb : ∀ᵐ z ∂(R : Measure ℝ), -ρ ≤ z)
    (hv : 0 < (R : Measure ℝ).real univ) :
    ∫ x, shortfall 0 x ∂(X : Measure ℝ) ≤
      positiveMean ρ ((R : Measure ℝ).real univ) * failure X := by
  let v := (R : Measure ℝ).real univ
  let L := positiveMean ρ v
  have hL : ρ < L := (mean_root hr hv).1
  have hL' : L^2 = v + ρ * L := (mean_root hr hv).2
  have hprod := short_product_int hr h.exp
  have hs := below_int (-ρ) (jumpSpread X R)
  have he := h.parts (shortfall_primitive (-ρ)) (below_measurable _) hs hprod
  have hu : (∫ x, (0-x) * shortfall (-ρ) x ∂(X : Measure ℝ)) ≤ v * failure X := by
    rw [he]
    have h' : (∫ z, jumpAverage X (below (-ρ)) z ∂(R : Measure ℝ)) ≤
        ∫ _z : ℝ, failure X ∂(R : Measure ℝ) :=
      integral_mono_ae (jumpAverage_integrable hs) (integrable_const _)
        (hb.mono fun _ hz => spread_bound hr X hz)
    rwa [integral_const, smul_eq_mul] at h'
  have hl : (∫ x, (2*L-ρ)*shortfall 0 x - L^2 * below 0 x ∂(X : Measure ℝ)) ≤
      ∫ x, (0-x)*shortfall (-ρ) x ∂(X : Measure ℝ) := by
    apply integral_mono (((neg_int h.exp.first).const_mul _).sub ((below_int ..).const_mul _)) hprod
    intro x
    dsimp only
    simp only [Pi.sub_apply, shortfall, below_formula]
    split_ifs <;> nlinarith [sq_nonneg (L+x), sq_nonneg (L-ρ),
      show 0 < 2*L-ρ by linarith]
  rw [integral_sub ((neg_int h.exp.first).const_mul _) ((below_int ..).const_mul _),
    integral_const_mul, integral_const_mul, below_average] at hl
  apply (mul_le_mul_iff_right₀ (by linarith : 0 < 2*L-ρ)).mp
  change _ - L^2 * failure X ≤ _ at hl
  change _ ≤ (2*L-ρ)*(L * failure X)
  linarith only [hu, hl, congrArg (fun a => a * failure X) hL']

end

end LargeKT.Halfline
