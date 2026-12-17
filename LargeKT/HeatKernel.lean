module

public import LargeKT.Quantile

/-! The Gaussian kernel, using the standard deviation as time. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set

namespace LargeKT.Heat

noncomputable section

def K (t x y : ℝ) := pdf ((y-x)/t) / t
def Kx (t x y : ℝ) := K t x y * (y-x) / t^2
def Kxx (t x y : ℝ) := K t x y * ((y-x)^2 - t^2) / t^4

variable {t : ℝ}

theorem kernel_dx (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => K t z y) (Kx t x y) x := by
  have h := ((hasDerivAt_id' x).const_sub y).div_const t
  have hd := (HasDerivAt.comp x (pdf_deriv _) h).div_const t
  unfold Kx K
  convert hd using 1
  dsimp only [Function.comp_def]
  field_simp

theorem kernel_dxx (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun z => Kx t z y) (Kxx t x y) x := by
  have hd := ((kernel_dx ht x y).fun_mul ((hasDerivAt_id' x).const_sub y)).div_const (t^2)
  convert hd using 1
  · rfl
  unfold Kxx Kx
  field_simp
  ring

theorem kernel_dt (ht : 0 < t) (x y : ℝ) :
    HasDerivAt (fun s => K s x y) (t * Kxx t x y) t := by
  have h := (hasDerivAt_const t (y-x)).fun_div (hasDerivAt_id' t) ht.ne'
  have hd := (HasDerivAt.comp t (pdf_deriv _) h).fun_div (hasDerivAt_id' t) ht.ne'
  convert hd using 1
  · rfl
  unfold Kxx K
  dsimp only [Function.comp_def]
  field_simp
  ring

@[fun_prop] theorem pdf_continuous : Continuous pdf :=
  continuous_iff_continuousAt.mpr fun x => (pdf_deriv x).continuousAt

theorem kernel_eq_pdf (ht : 0 < t) (x y : ℝ) :
    K t x y = gaussianPDFReal x (.mk (t^2) (sq_nonneg _)) y := by
  simp only [K, pdf, gaussianPDFReal_def, NNReal.coe_mk, NNReal.coe_one, mul_one,
    sub_zero, Real.sqrt_mul (show (0:ℝ) ≤ 2 * Real.pi by positivity), Real.sqrt_sq ht.le]
  rw [show -((y-x)/t)^2 / 2 = -(y-x)^2 / (2*t^2) by field_simp]
  ring

/-- A version of differentiation under the integral on a compact interval. -/
theorem compact_deriv {F D : ℝ → ℝ → ℝ} {x a b R : ℝ} (hx : x ∈ Ioo a b)
    (hf : ∀ t ∈ Icc a b, Continuous (F t))
    (hd : ContinuousOn (fun p : ℝ × ℝ => D p.1 p.2) (Icc a b ×ˢ Icc (-R) R))
    (h : ∀ t ∈ Icc a b, ∀ y, HasDerivAt (fun z => F z y) (D t y) t) :
    HasDerivAt (fun z => ∫ y in Icc (-R) R, F z y) (∫ y in Icc (-R) R, D x y) x := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd
  have hx' : x ∈ Icc a b := ⟨hx.1.le, hx.2.le⟩
  have hn := Icc_mem_nhds hx.1 hx.2
  have hdx : ContinuousOn (D x) (Icc (-R) R) :=
    hd.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => ⟨hx', hy⟩)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => C) hn ?_ ((hf _ hx').integrableOn_Icc)
    (hdx.aestronglyMeasurable measurableSet_Icc) ?_ (integrable_const C) ?_).2
  · exact eventually_of_mem hn fun t ht => (hf t ht).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy
    exact fun t ht => hC (t,y) ⟨ht, hy⟩
  · exact Eventually.of_forall fun y t ht => h t ht y

end

end LargeKT.Heat
