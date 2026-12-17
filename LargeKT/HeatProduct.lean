module

public import LargeKT.HeatQuantile

/-! Tensorization of the one-dimensional quantile maximum principle. -/

@[expose] public section

open Finset Filter Set MeasureTheory ProbabilityTheory

namespace LargeKT.Heat

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
variable {ι ι' : Type} [Fintype ι] [Nonempty ι] [Fintype ι'] {w : ι → ℝ} {l b : ℝ}

def line (v : E) := γ.map (fun z => z • v)

instance line_prob (v : E) : IsProbabilityMeasure (line v) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop : AEMeasurable (fun z : ℝ => z • v) γ)).mpr
    inferInstance

theorem line_char (x v : E) :
    charFun (line v) x = Complex.exp (-((inner ℝ v x : ℝ) : ℂ)^2 / 2) := by
  have he : charFun (line v) x = charFun γ (inner ℝ v x) := by
    rw [line, charFun_apply, integral_map (by fun_prop) (by fun_prop), charFun_apply_real]
    apply integral_congr_ae
    filter_upwards with z
    simp [real_inner_smul_left, mul_comm]
  rw [he, charFun_gaussianReal]
  simp
  ring_nf

def sectionMean (v : E) (f : E → ℝ) (x : E) := ∫ z, f (x + z • v) ∂γ

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem bounded_integrable {f : E → ℝ} (hf : Continuous f)
    (hb : ∀ y, f y ∈ Icc (normalCDF l) (normalCDF b)) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable 1 (Eventually.of_forall fun y => by
    rw [Real.norm_of_nonneg ((cdf_range l).1.le.trans (hb y).1)]
    exact (hb y).2.trans (cdf_range b).2.le)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem section_continuous (v : E) {f : E → ℝ} (hf : Continuous f)
    (hb : ∀ y, f y ∈ Icc (normalCDF l) (normalCDF b)) : Continuous (sectionMean v f) := by
  unfold sectionMean
  refine continuous_of_dominated (bound := fun _ => 1)
    (fun _ => by fun_prop) ?_ (integrable_const _) (Eventually.of_forall fun _ => by fun_prop)
  intro x
  refine Eventually.of_forall fun z => ?_
  rw [Real.norm_of_nonneg ((cdf_range l).1.le.trans (hb _).1)]
  exact (hb _).2.trans (cdf_range b).2.le

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem section_bounds (v : E) {f : E → ℝ} (hf : Continuous f)
    (hb : ∀ y, f y ∈ Icc (normalCDF l) (normalCDF b)) (x : E) :
    sectionMean v f x ∈ Icc (normalCDF l) (normalCDF b) := by
  simpa [H, sectionMean] using heat_bounds (f := fun z : ℝ => f (x + z • v))
    (by fun_prop) (fun _ => hb _) 1 0

theorem section_integral (μ : Measure E) [IsProbabilityMeasure μ] (v : E)
    {f : E → ℝ} (hf : Continuous f) (hb : ∀ y, f y ∈ Icc (normalCDF l) (normalCDF b)) :
    ∫ x, f x ∂μ ∗ line v = ∫ x, sectionMean v f x ∂μ := by
  rw [integral_conv (bounded_integrable hf hb _)]
  apply integral_congr_ae
  filter_upwards with x
  exact integral_map (by fun_prop : AEMeasurable (fun z : ℝ => z • v) γ)
    (f := fun y => f (x+y)) (by fun_prop)

theorem along_basis (e : OrthonormalBasis ι' ℝ E)
    (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2*w i ≤ ∑ j, w j)
    (htail : TailCondition w l b) (S : Finset ι') :
    ∃ μ : Measure E, IsProbabilityMeasure μ ∧
      (∀ v, charFun μ v =
        Complex.exp (∑ j ∈ S, -((inner ℝ (e j) v : ℝ) : ℂ)^2 / 2)) ∧
      ∀ (f : ι → E → ℝ) (R : ℝ), 0 ≤ R →
        (∀ i, Continuous (f i)) →
        (∀ i x, f i x ∈ Icc (normalCDF l) (normalCDF b)) →
        (∀ i x j, j ∈ S → R ≤ |inner ℝ (e j) x| → f i x = normalCDF l) →
        (∀ x : ι → E, ∑ i, w i • x i = 0 → ∑ i, w i * normalQuantile (f i (x i)) ≤ 0) →
        ∑ i, w i * normalQuantile (∫ x, f i x ∂μ) ≤ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨Measure.dirac 0, inferInstance, fun v => by simp, ?_⟩
    intro f _ _ _ _ _ h0
    simpa using h0 (fun _ => 0) (by simp)
  | @insert j S hj ih =>
    obtain ⟨μ, hμ, hchar, hstep⟩ := ih
    refine ⟨μ ∗ line (e j), inferInstance, ?_, ?_⟩
    · intro v
      rw [charFun_conv, line_char, hchar, sum_insert hj, Complex.exp_add, mul_comm]
    intro f R hr hf hb hout h0
    simp_rw [fun i => section_integral μ (e j) (hf i) (hb i)]
    apply hstep (fun i => sectionMean (e j) (f i)) R hr
      (fun i => section_continuous _ (hf i) (hb i))
      (fun i => section_bounds _ (hf i) (hb i))
    · intro i x u hu hux
      have h (z : ℝ) : f i (x + z • e j) = normalCDF l := by
        apply hout i _ u (mem_insert_of_mem hu)
        simpa [inner_add_right, real_inner_smul_right, e.inner_eq_zero (ne_of_mem_of_not_mem hu hj)]
      simp [sectionMean, h]
    intro x hx
    let C := ∑ i, |inner ℝ (e j) (x i)|
    have hp : 0 ≤ C := sum_nonneg fun _ _ => abs_nonneg _
    let g (i : ι) (a : ℝ) := f i (x i + a • e j)
    apply gaussian_line (f := g) hw hbal htail (show 0 ≤ R + C from add_nonneg hr hp)
      (fun i => by unfold g; fun_prop) (fun i _ => hb i _)
    · intro i z hz
      apply hout i _ j (mem_insert_self ..)
      rw [inner_add_right, real_inner_smul_right, e.inner_eq_ite, ite_eq_left rfl, mul_one]
      have hle : |inner ℝ (e j) (x i)| ≤ C :=
        single_le_sum (f := fun i => |inner ℝ (e j) (x i)|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have hu : |z| ≤ |inner ℝ (e j) (x i) + z| + |inner ℝ (e j) (x i)| := by
        simpa using abs_sub (inner ℝ (e j) (x i) + z) (inner ℝ (e j) (x i))
      linarith
    · intro a ha
      apply h0 (fun i => x i + a i • e j)
      simp only [smul_add, smul_smul, sum_add_distrib, hx, ← sum_smul, ha, zero_smul, add_zero]

theorem gaussian_functional (hw : ∀ i, 0 < w i) (hbal : ∀ i, 2*w i ≤ ∑ j, w j)
    (htail : TailCondition w l b) (f : ι → E → ℝ) {R : ℝ} (hr : 0 ≤ R)
    (hf : ∀ i, Continuous (f i)) (hb : ∀ i x, f i x ∈ Icc (normalCDF l) (normalCDF b))
    (hout : ∀ i x, R ≤ ‖x‖ → f i x = normalCDF l)
    (h0 : ∀ x : ι → E, ∑ i, w i • x i = 0 → ∑ i, w i * normalQuantile (f i (x i)) ≤ 0) :
    ∑ i, w i * normalQuantile (∫ x, f i x ∂stdGaussian E) ≤ 0 := by
  let e := stdOrthonormalBasis ℝ E
  obtain ⟨μ, _, hchar, hall⟩ := along_basis e hw hbal htail Finset.univ
  have heq : μ = stdGaussian E := by
    apply Measure.ext_of_charFun
    funext v
    rw [hchar, charFun_stdGaussian]
    have he : ∑ i, (inner ℝ (e i) v)^2 = ‖v‖^2 := by
      simpa [Real.norm_eq_abs, sq_abs] using e.sum_sq_norm_inner_right v
    congr 1
    simp_rw [← Finset.sum_div, sum_neg_distrib, ← Complex.ofReal_pow, ← Complex.ofReal_sum, he]
  rw [← heq]
  apply hall f R hr hf hb _ h0
  intro i x j _ h
  exact hout i x (h.trans (by simpa using abs_real_inner_le_norm (e j) x))

end

end LargeKT.Heat
