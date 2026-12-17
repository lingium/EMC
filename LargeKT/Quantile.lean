module

public import LargeKT.Selection
public import LargeKT.HeatMax
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Derivatives of the Gaussian distribution function and its inverse. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set

namespace LargeKT.Heat

noncomputable section

def pdf := gaussianPDFReal 0 1

theorem pdf_pos (x : ℝ) : 0 < pdf x := gaussianPDFReal_pos _ _ _ one_ne_zero

theorem pdf_deriv (x : ℝ) : HasDerivAt pdf (-x * pdf x) x := by
  have h := ((hasDerivAt_id' x).pow 2).neg.div_const 2
  have he := h.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹
  simp only [pdf, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
  convert he using 1
  simp
  ring

theorem cdf_deriv (x : ℝ) : HasDerivAt normalCDF (pdf x) x := by
  let a := x - 1
  have hc : Continuous pdf := continuous_iff_continuousAt.mpr fun y => (pdf_deriv y).continuousAt
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.add_const (normalCDF a)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds (by unfold a; linarith : a < x)] with y hy
  have hay : a ≤ y := le_of_lt hy
  rw [← sub_eq_iff_eq_add, intervalIntegral.integral_of_le hay]
  unfold normalCDF
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr hay) measurableSet_Iic]
  have hs : Iic y \ Iic a = Ioc a y := by ext; simp [and_comm]
  rw [hs, measureReal_def, gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc (fun t _ => gaussianPDFReal_nonneg 0 1 t))]
  rfl

theorem cdf_range (x : ℝ) : normalCDF x ∈ Ioo (0:ℝ) 1 := by
  have hp (y : ℝ) : 0 < normalCDF y :=
    lt_of_le_of_lt (show 0 ≤ normalCDF (y-1) from measureReal_nonneg)
      (normalCDF_strictMono (by linarith : y-1 < y))
  exact ⟨hp _, by linarith [hp (-x), normalCDF_neg x]⟩

theorem quantile_cdf (x : ℝ) : normalQuantile (normalCDF x) = x := by
  exact normalCDF_strictMono.injective (normalCDF_quantile (cdf_range x).1 (cdf_range x).2)

theorem quantile_mono : MonotoneOn normalQuantile (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  exact normalCDF_strictMono.le_iff_le.mp (by
    rwa [normalCDF_quantile ha.1 ha.2, normalCDF_quantile hb.1 hb.2])

theorem quantile_continuous {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ContinuousAt normalQuantile p := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    have hlt : normalCDF a < p := (normalCDF_strictMono ha).trans_eq (normalCDF_quantile hp.1 hp.2)
    filter_upwards [Ioo_mem_nhds hp.1 hp.2, lt_mem_nhds hlt] with q hq ha'
    exact normalCDF_strictMono.lt_iff_lt.mp (by rwa [normalCDF_quantile hq.1 hq.2])
  · intro a ha
    have hlt : p < normalCDF a := (normalCDF_quantile hp.1 hp.2).symm.trans_lt (normalCDF_strictMono ha)
    filter_upwards [Ioo_mem_nhds hp.1 hp.2, gt_mem_nhds hlt] with q hq ha'
    exact normalCDF_strictMono.lt_iff_lt.mp (by rwa [normalCDF_quantile hq.1 hq.2])

theorem quantile_deriv {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    HasDerivAt normalQuantile (pdf (normalQuantile p))⁻¹ p := by
  apply HasDerivAt.of_local_left_inverse (quantile_continuous hp) (cdf_deriv _) (pdf_pos _).ne'
  filter_upwards [Ioo_mem_nhds hp.1 hp.2] with q hq
  exact normalCDF_quantile hq.1 hq.2

end

end LargeKT.Heat
