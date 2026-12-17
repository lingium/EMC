module

public import LargeKT.HeatKernel

/-! Heat flow of a continuous bounded function with a constant tail. -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory Set

namespace LargeKT.Heat

noncomputable section

abbrev γ := gaussianReal 0 1

def H (f : ℝ → ℝ) (t x : ℝ) := ∫ z, f (x + t*z) ∂γ

def Hx (f : ℝ → ℝ) (c R t x : ℝ) := ∫ y in Icc (-R) R, Kx t x y * (f y - c)

def Hxx (f : ℝ → ℝ) (c R t x : ℝ) := ∫ y in Icc (-R) R, Kxx t x y * (f y - c)

variable {f : ℝ → ℝ} {c R t : ℝ}

theorem flow_integrable (hf : Continuous f) (hb : ∀ z, f z ∈ Ioo (0:ℝ) 1)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun z =>
    by rw [Real.norm_of_nonneg (hb z).1.le]; exact (hb z).2.le)

theorem flow_continuous (hf : Continuous f) (hb : ∀ z, f z ∈ Ioo (0:ℝ) 1) :
    Continuous (fun p : ℝ × ℝ => H f p.1 p.2) := by
  unfold H
  apply continuous_iff_continuousAt.mpr
  intro p
  refine tendsto_integral_filter_of_dominated_convergence (μ := γ)
    (F := fun p : ℝ × ℝ => fun z => f (p.2 + p.1 * z)) (fun _ => 1)
    (Eventually.of_forall fun _ => by fun_prop) ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun q => Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg (hb _).1.le]
    exact (hb _).2.le
  · exact Eventually.of_forall fun z => (show Continuous
      (fun p : ℝ × ℝ => f (p.2 + p.1 * z)) by fun_prop).continuousAt

theorem flow_integral (hf : Continuous f) (hb : ∀ z, f z ∈ Ioo (0:ℝ) 1)
    (hout : ∀ z, R ≤ |z| → f z = c) (ht : 0 < t) (x : ℝ) :
    H f t x = (∫ y in Icc (-R) R, K t x y * (f y - c)) + c := by
  let v := NNReal.mk (t^2) (sq_nonneg _)
  have hv : v ≠ 0 := by
    intro he
    have h : t^2 = 0 := congrArg NNReal.toReal he
    nlinarith
  have hmap : γ.map (fun z => x + t*z) = gaussianReal x v := by
    rw [show (fun z : ℝ => x + t*z) = (x + ·) ∘ (t * ·) by rfl, ← Measure.map_map
      (by fun_prop) (by fun_prop), gaussianReal_map_const_mul, gaussianReal_map_const_add,
      mul_zero, zero_add, mul_one]
  rw [H, ← integral_map (by fun_prop : AEMeasurable (fun z => x + t*z) γ)
    hf.aestronglyMeasurable, hmap, ← sub_eq_iff_eq_add]
  have he : (∫ y, f y ∂gaussianReal x v) - c = ∫ y, f y - c ∂gaussianReal x v := by
    rw [integral_sub (flow_integrable hf hb _) (integrable_const _)]
    simp
  rw [he, gaussianReal_of_var_ne_zero _ hv, integral_withDensity_eq_integral_toReal_smul
    (measurable_gaussianPDF _ _) (Eventually.of_forall fun _ => gaussianPDF_lt_top)]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (by
    intro y hy
    have h := le_of_not_gt (fun h => hy (Ioo_subset_Icc_self (abs_lt.mp h)))
    rw [hout y h, sub_self, mul_zero])]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro y
  dsimp only
  rw [kernel_eq_pdf ht, gaussianPDF_def, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg ..),
    smul_eq_mul]

theorem flow_dx (hf : Continuous f) (hb : ∀ z, f z ∈ Ioo (0:ℝ) 1)
    (hout : ∀ z, R ≤ |z| → f z = c) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (H f t) (Hx f c R t x) x := by
  rw [funext (flow_integral hf hb hout ht)]
  apply HasDerivAt.add_const
  apply compact_deriv (F := fun z y => K t z y * (f y - c))
    (D := fun z y => Kx t z y * (f y - c)) (by constructor <;> linarith : x ∈ Ioo (x-1) (x+1))
  · intro z _
    unfold K
    fun_prop (disch := positivity)
  · unfold Kx K
    fun_prop (disch := positivity)
  · exact fun z _ y => (kernel_dx ht z y).mul_const _

theorem flow_dxx (hf : Continuous f) (c R : ℝ) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (Hx f c R t) (Hxx f c R t x) x := by
  apply compact_deriv (F := fun z y => Kx t z y * (f y - c))
    (D := fun z y => Kxx t z y * (f y - c)) (by constructor <;> linarith : x ∈ Ioo (x-1) (x+1))
  · intro z _
    unfold Kx K
    fun_prop (disch := positivity)
  · unfold Kxx K
    fun_prop (disch := positivity)
  · exact fun z _ y => (kernel_dxx ht z y).mul_const _

end

theorem flow_dt (hf : Continuous f) (hb : ∀ z, f z ∈ Ioo (0:ℝ) 1)
    (hout : ∀ z, R ≤ |z| → f z = c) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s => H f s x) (t * Hxx f c R t x) t := by
  have hi : t ∈ Ioo (t/2) (t+1) := by constructor <;> linarith
  have hp {s : ℝ} (hs : s ∈ Icc (t/2) (t+1)) : 0 < s := by linarith [hs.1]
  have hd : HasDerivAt (fun s => ∫ y in Icc (-R) R, K s x y * (f y - c))
      (t * Hxx f c R t x) t := by
    rw [Hxx, ← integral_const_mul]
    apply compact_deriv (F := fun s y => K s x y * (f y - c))
      (D := fun s y => s * (Kxx s x y * (f y - c))) hi
    · intro z hz
      have := hp hz
      unfold K
      fun_prop (disch := positivity)
    · have hne : ∀ p ∈ Icc (t/2) (t+1) ×ˢ Icc (-R) R, (p.1 : ℝ) ≠ 0 :=
        fun _ h => (hp h.1).ne'
      unfold Kxx K
      fun_prop (disch := first | exact hne | intro p h; exact pow_ne_zero _ (hne p h))
    · intro z hz y
      rw [← mul_assoc]
      exact (kernel_dt (hp hz) x y).mul_const _
  apply (hd.add_const c).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact flow_integral hf hb hout hs x

end LargeKT.Heat
